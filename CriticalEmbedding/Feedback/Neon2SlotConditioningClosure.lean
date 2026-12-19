import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

/-!
# Unconditional Pre-State `SlotInverseConditioning` Closure from `OriginalRadialRoomTrace`

Closes the final conditioning seam between `Neon2TwoBandRootEntrance` (`cbk` at radius `r`,
`book := halfRadiusTemplates cbk` at radius `r / 2`, `bank : book.Anchors`,
`OriginalRadialRoomTrace bank R true`, `PurchasedNormalRowBounds ... I_row`) and
`Neon2HermiteStepSolver.SlotInverseConditioning` / `Neon2WeightedHermiteClosure` (importing ONLY
`NativeSmoothedShapeElection` so it compiles cleanly on unmodified `origin/main` without colliding
with `Feedback.MaterialHaarRoom`, and exporting `RadialSlotConditioningData` whose 9 fields match
`SlotInverseConditioning` verbatim!):

1. **Section 1 — Pure Linear-Algebraic & Algebraic Gram Bounds (ZERO `CFC.sqrt` continuity!)**:
   - `isClosed_hasBoundedRightInverse`: closedness of `{C | ∃ R_inv, C.comp R_inv = id ∧ ‖R_inv‖ ≤ I_row}`.
   - `linearIndependent_left_of_nativePhysicalSampleAt`: linear independence of `q_left : Fin 2 → C.ker`
     from `(phaseRowGram T.1 T.2).PosDef`.
   - `mixedStressRangeSection_spec_of_nativePhysicalSampleAt`: exact equivalence
     `(∀ i, r (q_left i) = 0) ↔ M₀ (mixedStressRangeSection j C ξ r) = r`.
   - `gramPriceMajorant` & `ordinaryGramPrice_le_gramPriceMajorant`: bounds the entire `B_gram`
     expression `(1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U)^2 *
     (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹)` purely by a continuous function of
     `G := phaseRowGram pair.1 pair.2` using `sqrtWeightedColumns_gram_eq_phaseRowGram`!
2. **Section 2 — Compact Half-Radius Tube & Strictly Pre-State Conditioning Bounds**:
   - `halfRadiusTemplates`: the exact `r / 2` template book already exposed by `Neon2TwoBandRootEntrance`.
   - `cell_halfRadius_conditioning_bounds` & `exists_prestate_book_slot_conditioning_bounds`:
     strictly pre-state positive `(floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp)` uniformly
     controlling every `(i, side, room, center)` of `cbk` over its compact half-radius tube
     `tube_k × [0, r/2] × L_k × [1, 1 + r/2]`.
3. **Section 3 — Unconditional `RadialSlotConditioningData` Discharge from `OriginalRadialRoomTrace`**:
   - `RadialSlotConditioningData`: the exact 9 fields of `SlotInverseConditioning` on `MaterialHaarRoom`.
   - `slotInverseConditioning_of_halfRadius_radial_room_trace`: constructs an explicit 1-slot
     `MaterialHaarRoom` `P_slot` on `R.normal` (`window = R.packet.window`, `basis = eb`,
     `samplingRadius = a`) whose frequency and `fieldRatio` match `R.packet.original j_R` and
     `R.packet.fieldRatio j_R c θ` **verbatim**, and discharges
     `RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε floor cap_ang B_gram B_comp B_left`,
     `‖ξ‖ ≤ freq`, and `‖β‖ ≤ Bβ` unconditionally from `OriginalRadialRoomTrace bank R true` +
     `PurchasedNormalRowBounds` + Joint-LLL `SpectralSeparated`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2SlotConditioningClosure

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
    (C : S →L[ℝ] Out) (D : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (a : Fin n) (k : Fin 2) :
    (nativePhysicalPair j met eb C D ξ β Q).1 a k =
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
    (C : S →L[ℝ] Out) (D : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (H : Matrix (Fin n) (Fin n) ℂ)
    (phys : NativePhysicalSampleAt j met eb C D ξ β Q H) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ (⟨Q i, (phys.2.1 i).1⟩ : C.ker)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hQ0 : ∑ i : Fin 2, c i • Q i = 0 := by
    have h1 := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using h1
  let T := nativePhysicalPair j met eb C D ξ β Q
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
    rw [← hHT, Matrix.mulVec_mulVec, hT1v, Matrix.mulVec_zero]
  have hG0 : star v ⬝ᵥ (phaseRowGram T.1 T.2 *ᵥ v) = 0 := by
    simp only [phaseRowGram, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      hT1v, hT2v, Matrix.mulVec_zero, sub_self, smul_zero, dotProduct_zero]
  have hgram : (phaseRowGram T.1 T.2).PosDef := phys.2.2.2.2.2.2.1
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hgram.2 v hne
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
    (C : S →L[ℝ] Out) (D : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (Q : Fin 2 → S) (H : Matrix (Fin n) (Fin n) ℂ)
    (hfinK : Module.finrank ℝ C.ker = n)
    (hker2 : Module.finrank ℝ (mixedStressPencil j C ξ).ker = 2)
    (phys : NativePhysicalSampleAt j met eb C D ξ β Q H) :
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
      linearIndependent_left_of_nativePhysicalSampleAt j met eb C D ξ β Q H phys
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
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ hformula
    have hadj : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.adjugate i k) S_pos := by
      fin_cases i <;> fin_cases k
      · simpa [Matrix.adjugate_fin_two] using hentry 1 1
      · simpa [Matrix.adjugate_fin_two] using (hentry 0 1).neg
      · simpa [Matrix.adjugate_fin_two] using (hentry 1 0).neg
      · simpa [Matrix.adjugate_fin_two] using hentry 0 0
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
      continuousOn_finset_sum _ fun i _ ↦ continuousOn_finset_sum _ fun k _ ↦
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
    simp only [Matrix.conjTranspose_apply, star_def, Complex.conj_mul']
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
    apply add_le_add_left
    calc
      ∑ i : Fin 2, ∑ l : Fin n, ‖((G⁻¹ * Uᴴ) i l)‖
        ≤ ∑ i : Fin 2, ∑ l : Fin n, ∑ k : Fin 2, ‖G⁻¹ i k‖ * Real.sqrt ((G k k).re) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Matrix.conjTranspose_apply, star_def, Complex.norm_conj]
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

/-! ## Section 2: Compact Half-Radius Tube & Strictly Pre-State Book Conditioning Bounds -/

section PreStateBookConditioning

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

private theorem markHessianForm_smul_real {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (part : ℂ →L[ℝ] ℝ) :
    markHessianForm (α • H) (EuclideanSpace.equiv (Fin n) ℝ) part =
      α • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part := by
  ext u v
  simp [markHessianForm, materialPhaseBilinear, Matrix.smul_apply, map_smul, Finset.mul_sum,
    smul_eq_mul, mul_left_comm, mul_assoc, mul_comm]

private theorem markHessianForm_continuous {n : ℕ} (part : ℂ →L[ℝ] ℝ) :
    Continuous (fun H : Matrix (Fin n) (Fin n) ℂ ↦
      markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ]
      (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)) :=
    { toFun := fun H ↦ markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part
      map_add' := fun H₁ H₂ ↦ by
        ext u v
        simp [markHessianForm, materialPhaseBilinear, Matrix.add_apply, map_add, add_mul, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun α H ↦ markHessianForm_smul_real α H part }
  exact LinearMap.continuous_of_finiteDimensional L

/-- Compact half-radius conditioning bounds for ONE template cell `k : T.centers` of a
`ReferenceOutputRoom.SamplingTemplate` at full radius `r > 0`, valid for every perturbed raw jet
`w` within `r / 2` of `T.window k` whose row admits a right inverse of norm `≤ I_row`, every
angular shift `scale ∈ [0, r/2]`, `t ∈ L_k`, and radial dilation `α ∈ [1, 1 + r/2]`. -/
theorem cell_halfRadius_conditioning_bounds
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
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
    (I_row : ℝ) (hI0 : 0 ≤ I_row)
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
    ∃ floor cap_ang freq Bβ B_left B_gram B_comp : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧ 0 < B_gram ∧ 0 < B_comp ∧
      ∀ z : anchors, z ∈ T.window k →
        ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w, cell.sectionPoint w + scale • t)
            let ξ := src.chart (1, cell.angle pt)
            let gain := radialGroundGain n α / α
            let pair := nativePhysicalPair j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
            (∀ u : CriticalEmbedding.E n,
              floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
            ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
            ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
            ‖α • ξ‖ ≤ freq ∧
            ‖(fun i : Fin 2 ↦ gain • cell.right pt i)‖ ≤ Bβ ∧
            (∀ i : Fin 2, ‖gain⁻¹ • cell.left pt i‖ ≤ B_left) ∧
            gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
            ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
              (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k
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
      simpa only [dist_eq_norm] using
        (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val) ≤ r from
          (le_max_left _ _).trans ((le_max_right _ _).trans hw))
    have dj : ‖w.2.2 - outputOrbitJet (room.jet angular) z.val‖ ≤ r := by
      simpa only [dist_eq_norm] using
        (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val) ≤ r from
          (le_max_right _ _).trans ((le_max_right _ _).trans hw))
    exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (σ z.val.1)
      (by simpa only [sub_self, norm_zero] using hr.le) (sg z.val.1)
      (by simpa only [sub_self, abs_zero] using hr.le)).1
  -- Build compact half-radius tube with bounded right inverse!
  let sumTube : Set Raw :=
    (fun p : Raw × Raw ↦ p.1 + p.2) '' ((closure family) ×ˢ Metric.closedBall (0 : Raw) (r / 2))
  let invSet : Set Raw :=
    {w : Raw | ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row}
  let tube : Set Raw := sumTube ∩ invSet
  have hcl_comp : IsCompact (closure family) :=
    kb.of_isClosed_subset isClosed_closure (closure_minimal hincl kb.isClosed)
  have hsum_comp : IsCompact sumTube :=
    (hcl_comp.prod (isCompact_closedBall (0 : Raw) (r / 2))).image (continuous_fst.add continuous_snd)
  have hinv_closed : IsClosed invSet :=
    (isClosed_hasBoundedRightInverse (S := S) (Out := Out) I_row).preimage
      (continuous_fst.comp continuous_snd)
  have htube_comp : IsCompact tube := hsum_comp.inter_right hinv_closed
  have htube_works : ∀ w ∈ tube, cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro w ⟨⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩, _⟩
    have hu_le : ‖u‖ ≤ r / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    have hdx : dist (x + u) x ≤ r / 2 := by simpa only [dist_eq_norm, add_sub_cancel_left] using hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact hwf v hv (x + u) ((dist_triangle _ x _).trans (by linarith))
  have htube_onto : ∀ w ∈ tube, Function.Surjective w.2.1 := by
    rintro w ⟨_, R_inv, hcomp, _⟩ y
    exact ⟨R_inv y, by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Out →L[ℝ] Out ↦ L y) hcomp⟩
  have htube_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2)
      (hinv : ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) :
      w ∈ tube := by
    refine ⟨⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩, hinv⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  -- 1. Uniform complementary section bound directly from `CompactNativeJetSampling`!
  have hL_comp : IsCompact L_k := compact x_k cell.d
  obtain ⟨B_comp, hBcomp_pos, hBcomp_bd⟩ :=
    cell.exists_uniform_radial_mixedStressRangeSection_bound_on_tube j met eb src
      htube_comp hL_comp htube_works hsm_guard htube_onto (ρ := r / 2)
      ⟨(half_pos hr).le, (half_le_self hr.le).trans hscale_r⟩
  -- 2. Compact product domain `D := tube ×ˢ (Icc 0 (r/2) ×ˢ L_k) ×ˢ Icc 1 (1 + r/2)`
  let D := tube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
  have hD_comp : IsCompact D :=
    htube_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
  let ptOf : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Raw × NativeMarkSource 96 cell.d :=
    fun p ↦ (p.1, cell.sectionPoint p.1 + p.2.1.1 • p.2.1.2)
  have hpt_cont : ContinuousOn ptOf D := by
    have hsec : ContinuousOn cell.sectionPoint tube :=
      fun w hw ↦ (htube_works w hw).2.1.continuousAt.continuousWithinAt
    have hsecD : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ cell.sectionPoint p.1) D :=
      hsec.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact continuous_fst.continuousOn.prodMk
      (hsecD.add (((continuous_fst.comp (continuous_fst.comp continuous_snd)).smul
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousOn))
  have hpt_guard : MapsTo ptOf D cell.guard := by
    rintro ⟨w, ⟨scale, t⟩, α⟩ ⟨hw, ⟨hscale, ht⟩, _⟩
    rcases eq_or_lt_of_le hscale.1 with rfl | hpos
    · simpa only [ptOf, zero_smul, add_zero] using (htube_works w hw).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := htube_works w hw
      exact (hfiber scale hpos (hscale.2.trans ((half_le_self hr.le).trans hscale_r))).1 ht
  have hpt_phys : ∀ p ∈ D,
      NativePhysicalSampleAt j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p)) (cell.hessian (ptOf p)) := fun p hp ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := htube_works p.1 hp.1
    exact (hphys (ptOf p) (hpt_guard hp)).1
  -- Continuity of every cell field on `D`
  have hang_cont : ContinuousOn (fun p ↦ cell.angle (ptOf p)) D :=
    hsm_guard.2.2.2.continuousOn.comp hpt_cont hpt_guard
  have hξ_cont : ContinuousOn (fun p ↦ src.chart (1, cell.angle (ptOf p))) D :=
    src.chart.continuous.comp_continuousOn (continuousOn_const.prodMk hang_cont)
  have hright_cont (i : Fin 2) : ContinuousOn (fun p ↦ cell.right (ptOf p) i) D :=
    (hsm_guard.1 i).continuousOn.comp hpt_cont hpt_guard
  have hleft_cont (i : Fin 2) : ContinuousOn (fun p ↦ cell.left (ptOf p) i) D :=
    (hsm_guard.2.1 i).continuousOn.comp hpt_cont hpt_guard
  have hhess_cont : ContinuousOn (fun p ↦ cell.hessian (ptOf p)) D :=
    hsm_guard.2.2.1.continuousOn.comp hpt_cont hpt_guard
  have hα_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) D :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hα_pos : ∀ p ∈ D, 0 < p.2.2 := fun p hp ↦ zero_lt_one.trans_le hp.2.2.1
  have hgain_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
      radialGroundGain n p.2.2 / p.2.2) D :=
    (((radialGroundGain_smooth n).continuousOn.comp hα_cont hα_pos).div hα_cont
      fun p hp ↦ (hα_pos p hp).ne')
  have hgain_ne : ∀ p ∈ D, radialGroundGain n p.2.2 / p.2.2 ≠ 0 := fun p hp ↦
    (div_pos (radialGroundGain_pos n (hα_pos p hp)) (hα_pos p hp)).ne'
  -- Helper: positive finite upper bound on a continuous real function over compact `D`
  have bound_on_D (g : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → ℝ) (hg : ContinuousOn g D) :
      ∃ M : ℝ, 0 < M ∧ ∀ p ∈ D, g p ≤ M := by
    by_cases hne : D.Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := hD_comp.exists_isMaxOn hne hg
      exact ⟨max 1 (g p₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun p hp ↦ (hp₀ hp).trans (le_max_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  -- 2a. Positive damping floor via `D ×ˢ sphere 0 1`
  have hfloor_ex : ∃ floor : ℝ, 0 < floor ∧ ∀ p ∈ D, ∀ u : CriticalEmbedding.E n,
      floor * ‖u‖ ^ 2 ≤
        markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u := by
    let Sph : Set (CriticalEmbedding.E n) := Metric.sphere (0 : CriticalEmbedding.E n) 1
    let DS := D ×ˢ Sph
    have hDS_comp : IsCompact DS := hD_comp.prod (isCompact_sphere 0 1)
    let qForm : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n → ℝ :=
      fun x ↦ markHessianForm (x.1.2.2 • cell.hessian (ptOf x.1)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x.2 x.2
    have hqForm_cont : ContinuousOn qForm DS := by
      have hH : ContinuousOn (fun x : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n ↦
          markHessianForm (x.1.2.2 • cell.hessian (ptOf x.1)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) DS :=
        (markHessianForm_continuous Complex.imCLM).comp_continuousOn
          ((hα_cont.smul hhess_cont).comp continuous_fst.continuousOn fun _ hx ↦ hx.1)
      have h1 : ContinuousOn (fun x : (Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) × CriticalEmbedding.E n ↦
          markHessianForm (x.1.2.2 • cell.hessian (ptOf x.1)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x.2) DS :=
        hH.clm_apply continuous_snd.continuousOn
      exact h1.clm_apply continuous_snd.continuousOn
    have hqForm_pos (p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ)) (hp : p ∈ D)
        (u : CriticalEmbedding.E n) (hu : u ≠ 0) : 0 < qForm (p, u) := by
      have him : (phaseImaginaryWeight (cell.hessian (ptOf p))).PosDef := (hpt_phys p hp).2.2.2.2.1
      have hu_vec : (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ≠ 0 := by
        intro h0; apply hu; ext i
        exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
      have hpos_c : 0 < (star (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ⬝ᵥ
          ((phaseImaginaryWeight (cell.hessian (ptOf p))) *ᵥ
            (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)))).re :=
        (Complex.pos_iff.mp (him.2 _ hu_vec)).1
      have heq_base : markHessianForm (cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u =
          (star (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)) ⬝ᵥ
            ((phaseImaginaryWeight (cell.hessian (ptOf p))) *ᵥ
              (fun i : Fin n ↦ ((EuclideanSpace.equiv (Fin n) ℝ u i : ℝ) : ℂ)))).re := by
        simp only [markHessianForm, materialPhaseBilinear, phaseImaginaryWeight, dotProduct,
          Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply, star_def, Complex.conj_ofReal,
          Complex.ofReal_mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.imCLM_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      have hsm : qForm (p, u) = p.2.2 *
          markHessianForm (cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u := by
        dsimp only [qForm]
        rw [markHessianForm_smul_real]; rfl
      rw [hsm, heq_base]
      exact mul_pos (hα_pos p hp) hpos_c
    by_cases hne : DS.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hDS_comp.exists_isMinOn hne hqForm_cont
      have hx₀_ne : x₀.2 ≠ 0 := by
        intro h0; have hm := mem_sphere_zero_iff_norm.mp hx₀.2; rw [h0, norm_zero] at hm; norm_num at hm
      refine ⟨qForm x₀, hqForm_pos x₀.1 hx₀.1 x₀.2 hx₀_ne, fun p hp u ↦ ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let u₁ : CriticalEmbedding.E n := ‖u‖⁻¹ • u
        have hu₁_mem : u₁ ∈ Sph := by
          simp only [Sph, mem_sphere_zero_iff_norm, u₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        have hle := hmin (show (p, u₁) ∈ DS from ⟨hp, hu₁_mem⟩)
        have hscale_q : qForm (p, u) = ‖u‖ ^ 2 * qForm (p, u₁) := by
          have hu_eq : u = ‖u‖ • u₁ := by simp only [u₁, smul_inv_smul₀ hnu.ne']
          conv_lhs => rw [hu_eq]
          dsimp only [qForm]
          simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        rw [hscale_q]
        nlinarith [sq_nonneg ‖u‖]
    · refine ⟨1, zero_lt_one, fun p hp u ↦ ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu₁_mem : ‖u‖⁻¹ • u ∈ Sph := by
          simp only [Sph, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        exact (hne ⟨(p, ‖u‖⁻¹ • u), hp, hu₁_mem⟩).elim
  obtain ⟨floor, hfloor_pos, hfloor_bd⟩ := hfloor_ex
  -- 2b. Hessian norm cap
  obtain ⟨cap_ang, hcap_pos, hcap_bd⟩ := bound_on_D
    (fun p ↦ max
      ‖markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖
      ‖markHessianForm (p.2.2 • cell.hessian (ptOf p)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖)
    (((markHessianForm_continuous Complex.imCLM).comp_continuousOn (hα_cont.smul hhess_cont)).norm.max
     ((markHessianForm_continuous Complex.reCLM).comp_continuousOn (hα_cont.smul hhess_cont)).norm)
  -- 2c. Frequency norm bound
  obtain ⟨freq, hfreq_pos, hfreq_bd⟩ := bound_on_D
    (fun p ↦ ‖p.2.2 • src.chart (1, cell.angle (ptOf p))‖)
    (hα_cont.smul hξ_cont).norm
  -- 2d. Right-column norm bound
  obtain ⟨Bβ, hBβ_pos, hBβ_bd⟩ := bound_on_D
    (fun p ↦ ‖(fun i : Fin 2 ↦ (radialGroundGain n p.2.2 / p.2.2) • cell.right (ptOf p) i)‖)
    (continuousOn_pi.mpr fun i ↦ hgain_cont.smul (hright_cont i)).norm
  -- 2e. Left-column norm bound
  obtain ⟨B_left, hBleft_pos, hBleft_bd⟩ := bound_on_D
    (fun p ↦ max
      ‖(radialGroundGain n p.2.2 / p.2.2)⁻¹ • cell.left (ptOf p) 0‖
      ‖(radialGroundGain n p.2.2 / p.2.2)⁻¹ • cell.left (ptOf p) 1‖)
    (((hgain_cont.inv₀ hgain_ne).smul (hleft_cont 0)).norm.max
     ((hgain_cont.inv₀ hgain_ne).smul (hleft_cont 1)).norm)
  -- 2f. Gram majorant bound via `fullShapeJetTable_smooth` + `gramPriceMajorant_continuousOn`
  let G_map : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun p ↦
      let pair := nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p))
      p.2.2 • phaseRowGram pair.1 pair.2
  have hG_cont : ContinuousOn G_map D := by
    have htab_cont (i : Fin 2) :
        ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
          fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i) (cell.left (ptOf p))) D := by
      have h1 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
          (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i) (cell.left (ptOf p))).1) D := by
        apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
        change ContinuousOn (fun p ↦ (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap
          (cell.right (ptOf p) i) (cell.left (ptOf p) l))) D
        exact (eb.coord a).toContinuousLinearMap.continuous.comp_continuousOn
          (((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_cont i)).clm_apply
            (hleft_cont l))
      have h2 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
          (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i) (cell.left (ptOf p))).2) D := by
        have hrinv_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            metricRowRightInverse met p.1.2.1) D := fun p hp ↦
          ((metricRowRightInverse_smooth met hmet_pos p.1.2.1 (htube_onto p.1 hp.1)).continuousAt.comp
            (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt).continuousWithinAt
        apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
        change ContinuousOn (fun p ↦ (mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p) i)) (metricRowRightInverse met p.1.2.1 (p.1.2.2 (eb a) (cell.left (ptOf p) l)))) D
        have hmix : ContinuousOn (fun p ↦ mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i)) D :=
          hξ_cont.clm_comp ((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_cont i))
        have hD_app : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            p.1.2.2 (eb a) (cell.left (ptOf p) l)) D :=
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.clm_apply
            continuousOn_const).clm_apply (hleft_cont l)
        exact hmix.clm_apply (hrinv_cont.clm_apply hD_app)
      exact h1.prodMk h2
    have hpair_cont : ContinuousOn (fun p ↦
        nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))) D := by
      have hopen (sel : (Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ) → Matrix (Fin n) (Fin 2) ℝ)
          (hsel : Continuous sel) :
          ContinuousOn (fun p ↦ openedRightTable (fun i ↦ sel (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2)
            (src.chart (1, cell.angle (ptOf p))) (cell.right (ptOf p) i) (cell.left (ptOf p))))) D := by
        apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
        have h0 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 0)
        have h1 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 1)
        exact (Complex.continuous_ofReal.comp_continuousOn h0).add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1))
      exact (hopen Prod.fst continuous_fst).prodMk (hopen Prod.snd continuous_snd)
    have hgram_cont : ContinuousOn (fun p ↦
        phaseRowGram
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).1
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).2) D := by
      have h1 := continuous_fst.comp_continuousOn hpair_cont
      have h2 := continuous_snd.comp_continuousOn hpair_cont
      have hconj {M_mat : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
          (hM : ContinuousOn M_mat D) : ContinuousOn (fun p ↦ (M_mat p)ᴴ) D :=
        continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
          Complex.continuous_conj.comp_continuousOn (((continuous_apply i).comp (continuous_apply l)).comp_continuousOn hM)
      have hmul {A_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin n) ℂ}
          {B_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
          (hA : ContinuousOn A_m D) (hB : ContinuousOn B_m D) :
          ContinuousOn (fun p ↦ A_m p * B_m p) D :=
        continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
          continuousOn_finset_sum _ fun m _ ↦
            (((continuous_apply m).comp (continuous_apply i)).comp_continuousOn hA).mul
              (((continuous_apply l).comp (continuous_apply m)).comp_continuousOn hB)
      exact continuousOn_const.smul ((hmul (hconj h1) h2).sub (hmul (hconj h2) h1))
    exact (Complex.continuous_ofReal.comp_continuousOn hα_cont).smul hgram_cont
  have hG_pos : MapsTo G_map D {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := fun p hp ↦ by
    have hpd : (phaseRowGram
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).1
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).2).PosDef := (hpt_phys p hp).2.2.2.2.2.2.1
    set G₀ := phaseRowGram
      (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p))).1
      (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p))).2
    change (p.2.2 • G₀).PosDef
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [show (starRingEnd ℂ) (G₀ b a) = G₀ a b from hpd.1.apply b a]
      ring
    · have hvp := Complex.pos_iff.mp (hpd.2 v hv)
      have hmul : star v ⬝ᵥ ((p.2.2 • G₀) *ᵥ v) = (p.2.2 : ℂ) * (star v ⬝ᵥ (G₀ *ᵥ v)) := by
        simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
      rw [hmul, Complex.pos_iff]
      refine ⟨?_, ?_⟩
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (hα_pos p hp) hvp.1
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hvp.2, mul_zero]
  obtain ⟨B_gram, hBgram_pos, hBgram_bd⟩ := bound_on_D (fun p ↦ gramPriceMajorant n (G_map p))
    ((gramPriceMajorant_continuousOn n).comp hG_cont hG_pos)
  refine ⟨floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp,
    hfloor_pos, hcap_pos, hfreq_pos, hBβ_pos, hBleft_pos, hBgram_pos, hBcomp_pos, ?_⟩
  intro z hz w hw hinv scale hscale t ht α hα
  have hw_tube : w ∈ tube := htube_mem z hz w hw hinv
  let p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) := (w, (scale, t), α)
  have hpD : p ∈ D := ⟨hw_tube, ⟨hscale, ht⟩, hα⟩
  refine ⟨hfloor_bd p hpD,
    (le_max_left _ _).trans (hcap_bd p hpD),
    (le_max_right _ _).trans (hcap_bd p hpD),
    hfreq_bd p hpD,
    hBβ_bd p hpD,
    fun i ↦ by fin_cases i; · exact (le_max_left _ _).trans (hBleft_bd p hpD); · exact (le_max_right _ _).trans (hBleft_bd p hpD),
    hBgram_bd p hpD, ?_⟩
  have h1 := hBcomp_bd w hw_tube scale hscale t ht α hα.1
  have hinv_le1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.1
  exact h1.trans (mul_le_of_le_one_left hBcomp_pos.le hinv_le1)

/-- The exact half-radius `OriginalTerminalTemplates` book exposed in `Neon2TwoBandRootEntrance`. -/
def halfRadiusTemplates {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r)
    (hr : 0 < r) :
    OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies (r / 2) where
  rooms := cbk.rooms
  cover := cbk.cover
  margin := fun i side room ↦ (half_le_self hr.le).trans (cbk.margin i side room)
  template := fun i side room ↦ (cbk.template i side room).smaller (r / 2) (half_pos hr) (half_le_self hr.le)

/-- **Strictly Pre-State Book Conditioning Bounds (`exists_prestate_book_slot_conditioning_bounds`)**:
From `cbk : OriginalTerminalTemplates ... r` (`0 < r`) and pre-state right-inverse bound `I_row ≥ 0`,
produces ONE finite positive 7-tuple `(floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp)` valid
uniformly across EVERY chart `i`, sign `side`, room, template center `k`, half-radius perturbed raw
jet `w` with right-inverse norm `≤ I_row`, shift `scale ∈ [0, r/2]`, `t ∈ L_k`, and radial dilation
`α ∈ [1, 1 + r/2]`. -/
theorem exists_prestate_book_slot_conditioning_bounds
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r)
    (hr : 0 < r)
    (hmet_pos : ∀ w : Vg, w ≠ 0 → 0 < met w w)
    (cp : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg ↦
        nominalShape (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (ca : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg ↦
        nominalJet (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (I_row : ℝ) (hI0 : 0 ≤ I_row) :
    let book := halfRadiusTemplates cbk hr
    ∃ floor cap_ang freq Bβ B_left B_gram B_comp : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧ 0 < B_gram ∧ 0 < B_comp ∧
      ∀ (i : «ι») (side : Bool) (a : book.Address i side)
        (w : ((HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg) × (CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)) ×
          ((Vg →L[ℝ] CriticalEmbedding.E qFrame) × (CriticalEmbedding.E n →L[ℝ] Vg →L[ℝ] CriticalEmbedding.E qFrame))),
        _root_.dist w ((a.mark, a.action), a.nominalJetPair book) ≤ r / 2 →
        (∃ R_inv : CriticalEmbedding.E qFrame →L[ℝ] Vg,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame) ∧ ‖R_inv‖ ≤ I_row) →
        let T := book.template i side a.room
        let cell := T.cell a.center
        let src := T.source a.center.val
        let L_a := bodies i (a.haarSheet (registry := book)) (a.haarArity (registry := book))
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_a, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let gain := radialGroundGain n α / α
          let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
          (∀ u : CriticalEmbedding.E n,
            floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
          ‖α • ξ‖ ≤ freq ∧
          ‖(fun l : Fin 2 ↦ gain • cell.right pt l)‖ ≤ Bβ ∧
          (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left) ∧
          gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
          ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
            (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  intro book
  let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
  have each (idx : Idx) :=
    cell_halfRadius_conditioning_bounds (cbk.template idx.1 idx.2.1 idx.2.2.1)
      hmet_pos (cp idx.1) (ca idx.1) (compact idx.1) I_row hI0 idx.2.2.2
  choose fl cap_a fr bb bl bg bc hfl hcap hfr hbb hbl hbg hbc hbd using each
  obtain ⟨floor, hfloor_pos, hfloor_le⟩ := positive_floor_on_finset fl hfl Finset.univ
  let sumMax (p : Idx → ℝ) : ℝ := 1 + ∑ idx : Idx, p idx
  have hsum_pos (p : Idx → ℝ) (hp : ∀ idx, 0 < p idx) : 0 < sumMax p := by
    have hnn : 0 ≤ ∑ idx : Idx, p idx := Finset.sum_nonneg fun idx _ ↦ (hp idx).le
    dsimp only [sumMax]; linarith
  have hsum_le (p : Idx → ℝ) (hp : ∀ idx, 0 < p idx) (idx : Idx) : p idx ≤ sumMax p := by
    have h1 := Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ idx)
    dsimp only [sumMax]; linarith
  refine ⟨floor, sumMax cap_a, sumMax fr, sumMax bb, sumMax bl, sumMax bg, sumMax bc,
    hfloor_pos, hsum_pos cap_a hcap, hsum_pos fr hfr, hsum_pos bb hbb, hsum_pos bl hbl,
    hsum_pos bg hbg, hsum_pos bc hbc, ?_⟩
  intro i side a w hw hinv T cell src L_a scale hscale t ht α hα
  let idx : Idx := ⟨i, side, a.room, a.center⟩
  let z_a : a.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(a.mark, a.action), a.inCore, a.orthogonal⟩
  have h_one := hbd idx z_a a.selected w hw hinv scale hscale t ht α hα
  refine ⟨fun u ↦ (mul_le_mul_of_nonneg_right (hfloor_le idx (Finset.mem_univ idx)) (sq_nonneg ‖u‖)).trans (h_one.1 u),
    h_one.2.1.trans (hsum_le cap_a hcap idx),
    h_one.2.2.1.trans (hsum_le cap_a hcap idx),
    h_one.2.2.2.1.trans (hsum_le fr hfr idx),
    h_one.2.2.2.2.1.trans (hsum_le bb hbb idx),
    fun l ↦ (h_one.2.2.2.2.2.1 l).trans (hsum_le bl hbl idx),
    h_one.2.2.2.2.2.2.1.trans (hsum_le bg hbg idx),
    h_one.2.2.2.2.2.2.2.trans (hsum_le bc hbc idx)⟩

end PreStateBookConditioning

/-! ## Section 3: Unconditional `RadialSlotConditioningData` Discharge from `OriginalRadialRoomTrace` -/

section RadialRoomTraceConditioning

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

/-- Exact 9-field linear-algebraic slot conditioning package on `MaterialHaarRoom`, matching
`Neon2DelayedHermiteSlotSolver.SlotInverseConditioning` verbatim (using `P.fieldRatio` and
`ordinaryPhysicalRowPrice` directly from `NativeSmoothedShapeElection`). -/
structure RadialSlotConditioningData
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)}
    {F₁ : M → CriticalEmbedding.E (criticalDim n)}
    {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F₁ chart σ₁}
    {yc : CriticalEmbedding.E n}
    (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : CriticalEmbedding.E n) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (ε floor cap B_gram B_comp B_left : ℝ) where
  std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  hsep : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε
  hgauss :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let H := field.angular.hessian pt
    let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    (∀ u : CriticalEmbedding.E n, floor * ‖u‖ ^ 2 ≤ imagH u u) ∧ ‖imagH‖ ≤ cap ∧ ‖realH‖ ≤ cap
  hcorank :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)).ker = 2
  hgram :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
    (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
      (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram
  T_comp : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)
  hT_spec :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    ∀ r : StrongDual ℝ (N₁.row c).ker,
      (∀ i : Fin 2, r (q_left i) = 0) ↔ mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt) (T_comp r) = r
  hT_norm : ∀ r : StrongDual ℝ (N₁.row c).ker, ‖T_comp r‖ ≤ B_comp * ‖r‖
  hleft :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    ∀ i : Fin 2, ‖field.angular.left pt i‖ ≤ B_left

/-- Internal stress-aligned builder: eliminating `N.stress = j₀` by `subst` so
`frozen_purchased_angular_field` constructs the 1-slot radial `MaterialHaarRoom` with zero casts. -/
private theorem radialSlotRoom_of_address_box
    {n : ℕ} {M A_stem Hh : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M]
    {P_cub K_cub : Type*} {κ_cub : Type*}
    [NormedAddCommGroup P_cub] [NormedSpace ℝ P_cub]
    [NormedAddCommGroup K_cub] [NormedSpace ℝ K_cub]
    [Fintype κ_cub]
    {F_ref : M → CriticalEmbedding.E (criticalDim n)}
    {e_ref : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ_ref : ℝ}
    (N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F_ref e_ref σ_ref)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    (stressEq : N.stress = j₀)
    {C₀ : StressCoordinateModel n →L[ℝ] CriticalEmbedding.E (criticalDim n - n)}
    {D₀ : CriticalEmbedding.E n →L[ℝ] StressCoordinateModel n →L[ℝ] CriticalEmbedding.E (criticalDim n - n)}
    (cell : NativeMarkedCell 96 A_stem P_cub (CriticalEmbedding.E n) (StressCoordinateModel n)
      (CriticalEmbedding.E (criticalDim n - n)) (Fin n))
    (src : NativeCubicCenter 96 j₀ (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ D₀ P_cub K_cub κ_cub)
    (stem : A_stem)
    (laws : Hh → ∀ k, Measure (NativeMarkSource 96 k))
    (bodies : Hh → ∀ k, Set (NativeMarkSource 96 k))
    (baseₗ : Hh) (hHaar : (laws baseₗ cell.d).IsAddHaarMeasure)
    (hComp : IsCompact (bodies baseₗ cell.d))
    (y : CriticalEmbedding.E n) (rad_box : ℝ) (hrad_pos : 0 < rad_box)
    (hdom_ball : Metric.ball y rad_box ⊆ N.domain)
    (hop_guard : IsOpen cell.guard) (hsm_guard : cell.smoothOnGuard)
    (hworks_ball : ∀ z ∈ Metric.ball y rad_box,
      cell.works j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        src (laws baseₗ cell.d) (bodies baseₗ cell.d) (frozen_mean_jet N stem z))
    (P_window : Set (CriticalEmbedding.E n)) (P_open : IsOpen P_window) (P_atCenter : y ∈ P_window)
    (P_graph : KernelAtlasChart N.row (N.row y).ker y)
    (P_coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E n)
    (P_inGraph : P_window ⊆ P_graph.domain) (P_inDomain : P_window ⊆ N.domain)
    (hP_sub_ball : P_window ⊆ Metric.ball y rad_box)
    (a : ℝ) (ha_pos : 0 < a) (ha_scale : a ≤ cell.scale)
    (mark_ang : CriticalEmbedding.E n → bodies baseₗ cell.d → MeanAngularMark n)
    (hmark_ang : ∀ z t,
      let jet := frozen_mean_jet N stem z
      let node := (jet, cell.sectionPoint jet + a • t.val)
      let damp := markHessianForm (cell.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      mark_ang z t = N.complexColumnMark z (src.chart (1, cell.angle node))
        (cell.right node 0) (cell.right node 1) (nativeGaussianMass damp))
    (hmass_ang : 0 < compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d) univ)
    (hreg_ang_ball : ContDiffOn ℝ ∞
      (fun z ↦ N.primaryColumn z (compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d)) (mark_ang z))
      (Metric.ball y rad_box))
    (hint_ang_ball : ∀ z ∈ Metric.ball y rad_box,
      Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t))
        (compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d)))
    (c : CriticalEmbedding.E n) (hc : c ∈ P_window)
    (hmet_c : N.metric c = registeredStressCoordinateMetric n)
    (u_ang : NativeMarkSource 96 cell.d) (hu_mem : u_ang ∈ bodies baseₗ cell.d)
    (s_rad : ℝ) (hs_mem : s_rad ∈ nativeRadialInterval)
    {ε floor cap_ang freq Bβ B_left B_gram B_comp : ℝ}
    (hsep : Endpoint.SpectralSeparated
      (nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (N.row c) (fderiv ℝ N.row c)
        (src.chart (1, cell.angle (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)))
        (cell.right (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))
        (cell.left (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))
        (cell.hessian (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))) ε)
    (hbd_slot :
      let pt_cell := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)
      let α := 1 + a * (s_rad + 1 / 2)
      let ξ := src.chart (1, cell.angle pt_cell)
      let gain := radialGroundGain n α / α
      let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (N.row c) (fderiv ℝ N.row c) ξ
        (cell.right pt_cell) (cell.left pt_cell)
      (∀ u : CriticalEmbedding.E n,
        floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
      ‖markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
      ‖markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
      ‖α • ξ‖ ≤ freq ∧
      ‖(fun l : Fin 2 ↦ gain • cell.right pt_cell l)‖ ≤ Bβ ∧
      (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt_cell l‖ ≤ B_left) ∧
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (N.row c).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ (N.row c) (α • ξ)) ≤ B_comp) :
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let pt_cell := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)
    let α := 1 + a * (s_rad + 1 / 2)
    ∃ (P_slot : MaterialHaarRoom (nativeRadialLaws laws) (nativeRadialBodies bodies) N y)
      (t_0 : nativeRadialBodies bodies (P_slot.sheet 0) (P_slot.arity 0))
      (hwin : P_slot.window = P_window),
      P_slot.basis = eb ∧
      P_slot.samplingRadius = a ∧
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • src.chart (1, cell.angle pt_cell) ∧
      P_slot.fieldRatio 0 c t_0 =
        nativePhysicalRatio j₀ met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell) (cell.hessian pt_cell) ∧
      Nonempty (RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε
        floor cap_ang B_gram B_comp B_left) ∧
      ‖(P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ freq ∧
      ‖(P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ Bβ := by
  classical
  subst stressEq
  intro met eb pt_cell α
  let Bdy := bodies baseₗ cell.d
  let rawJet := frozen_mean_jet N stem
  let offset := fun z ↦ cell.sectionPoint (rawJet z)
  have hmet_pos : ∀ w : StressCoordinateModel n, w ≠ 0 → 0 < met w w :=
    registeredStressCoordinateMetric_positive n
  have hy_ball : y ∈ Metric.ball y rad_box := Metric.mem_ball_self hrad_pos
  let G_ang := frozen_purchased_angular_field (N := N) (hy := hdom_ball hy_ball)
    (metric := met) (basis := eb) (source := src) (cell := cell) (stem := stem)
    (opened := hop_guard) (smooth := hsm_guard) (works := hworks_ball y hy_ball) hmet_pos
  have hoff_sm : ContDiffOn ℝ ∞ offset P_window := fun z hz ↦
    ((hworks_ball z (hP_sub_ball hz)).2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt
        (N.openDomain.mem_nhds (P_inDomain hz)))).contDiffWithinAt
  have hinside_ang (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : Bdy) :
      (z, offset z + a • t.val) ∈ G_ang.guard := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hworks_ball z (hP_sub_ball hz)
    exact ⟨P_inDomain hz, (hfiber a ha_pos ha_scale).1 t.property⟩
  let field_ang : MaterialHaarField N eb cell.d Bdy P_window a mark_ang :=
    { anchor := (y, offset y)
      frequency := fun p ↦ src.chart (1, cell.angle (frozen_mean_point (N := N) cell stem p))
      angular := G_ang
      offset := offset
      offsetSmooth := hoff_sm
      inside := hinside_ang
      realizes := fun z _ t ↦ hmark_ang z t }
  -- Balanced radial field on `N`
  let L_sp := nativeRadialSourceSplit cell.d
  let ptMap := fun p : CriticalEmbedding.E n × NativeMarkSource 96 (cell.d + 1) ↦ (p.1, L_sp p.2)
  have hptMap_sm : ContDiff ℝ ∞ ptMap := contDiff_fst.prodMk (L_sp.contDiff.comp contDiff_snd)
  obtain ⟨R_ang, hframes_rad, hguard_rad, hhess_rad, _, hcol_rad⟩ :=
    exists_balanced_radial_field_with_frames N field_ang.angular
  let anchor_rad := (field_ang.anchor.1, L_sp.symm (field_ang.anchor.2, 0))
  let freq_rad := fun p ↦ radialFactor (ptMap p) • field_ang.frequency (radialBasePoint (ptMap p))
  have hatAnchor : ptMap anchor_rad = (field_ang.anchor.1, (field_ang.anchor.2, 0)) := by
    simp [ptMap, anchor_rad]
  let ang_rad : NativeAngularField N eb (fderiv ℝ N.row) freq_rad anchor_rad :=
    { guard := ptMap ⁻¹' R_ang.guard
      isOpen_guard := R_ang.isOpen_guard.preimage hptMap_sm.continuous
      anchor := hatAnchor.symm ▸ R_ang.anchor
      inDomain := fun _ hp ↦ R_ang.inDomain _ hp
      right := fun p ↦ R_ang.right (ptMap p)
      left := fun p ↦ R_ang.left (ptMap p)
      hessian := fun p ↦ R_ang.hessian (ptMap p)
      face := R_ang.face.comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothRight := fun l ↦ (R_ang.smoothRight l).comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothLeft := fun l ↦ (R_ang.smoothLeft l).comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothHessian := R_ang.smoothHessian.comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      physical := fun _ hp ↦ R_ang.physical _ hp }
  let off_rad := fun z ↦ L_sp.symm (field_ang.offset z, a / 2)
  let eval_rad := fun z (t : nativeRadialBody Bdy) ↦ (z, off_rad z + a • t.val)
  let val_ang := fun z (t : nativeRadialBody Bdy) ↦
    (z, field_ang.offset z + a • (nativeRadialAngularKey Bdy t).val)
  let α_of := fun (t : nativeRadialBody Bdy) ↦ 1 + a * ((L_sp t.val).2 + 1 / 2)
  have hbase_rad (z : CriticalEmbedding.E n) (t : nativeRadialBody Bdy) :
      radialBasePoint (ptMap (eval_rad z t)) = val_ang z t := by
    simp [radialBasePoint, ptMap, eval_rad, val_ang, off_rad, nativeRadialAngularKey, L_sp]
  have hfac_rad (z : CriticalEmbedding.E n) (t : nativeRadialBody Bdy) :
      radialFactor (ptMap (eval_rad z t)) = α_of t := by
    simp [radialFactor, ptMap, eval_rad, off_rad, α_of]; ring
  have hinside_rad (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : nativeRadialBody Bdy) :
      ptMap (eval_rad z t) ∈ R_ang.guard := by
    rw [hguard_rad]
    refine ⟨hbase_rad z t ▸ field_ang.inside z hz _, ?_⟩
    change 0 < radialFactor (ptMap (eval_rad z t))
    rw [hfac_rad]
    have hlow : -(1 / 2 : ℝ) ≤ (L_sp t.val).2 := t.property.2.1
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha_pos.le (by linarith))
  let mark_rad : CriticalEmbedding.E n → nativeRadialBody Bdy → MeanAngularMark n :=
    fun z t ↦ N.complexColumnMark z (freq_rad (eval_rad z t))
      (ang_rad.right (eval_rad z t) 0) (ang_rad.right (eval_rad z t) 1)
      (ang_rad.gaussianMass (eval_rad z t))
  let field_rad : MaterialHaarField N eb (cell.d + 1) (nativeRadialBody Bdy) P_window a mark_rad :=
    { anchor := anchor_rad
      frequency := freq_rad
      angular := ang_rad
      offset := off_rad
      offsetSmooth := L_sp.symm.contDiff.comp_contDiffOn (field_ang.offsetSmooth.prodMk contDiffOn_const)
      inside := hinside_rad
      realizes := fun _ _ _ ↦ rfl }
  have hinteg_eq (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : nativeRadialBody Bdy) :
      N.primaryIntegrand z (mark_rad z t) =
        N.primaryIntegrand z (mark_ang z (nativeRadialAngularKey Bdy t)) := by
    rw [field_ang.realizes z hz (nativeRadialAngularKey Bdy t)]
    change N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _) =
      N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _)
    rw [N.complexColumnMark_value, N.complexColumnMark_value]
    change R_ang.unitColumn (ptMap (eval_rad z t)) = field_ang.angular.unitColumn (val_ang z t)
    rw [(hcol_rad _ (hinside_rad z hz t)).1, hbase_rad]
  letI : (laws baseₗ cell.d).IsAddHaarMeasure := hHaar
  let ν_ang := compactMaterialHaar Bdy (laws baseₗ cell.d)
  let ν_rad := compactMaterialHaar (nativeRadialBody Bdy) (nativeRadialLaw (laws baseₗ cell.d))
  have hproj_law : ν_rad.map (nativeRadialAngularKey Bdy) = ν_ang :=
    nativeRadialLaw_angular (laws baseₗ cell.d) Bdy hComp
  have hmass_rad : 0 < ν_rad univ := by
    have h1 := congrArg (fun ν : Measure Bdy ↦ ν univ) hproj_law
    rw [Measure.map_apply (nativeRadialAngularKey_continuous Bdy).measurable MeasurableSet.univ,
      preimage_univ] at h1
    exact h1.symm ▸ hmass_ang
  have hint_rad (z : CriticalEmbedding.E n) (hz : z ∈ P_window) :
      Integrable (fun t ↦ N.primaryIntegrand z (mark_rad z t)) ν_rad := by
    have h1 := hint_ang_ball z (hP_sub_ball hz)
    change Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t)) ν_ang at h1
    rw [← hproj_law] at h1
    exact (h1.comp_measurable (nativeRadialAngularKey_continuous Bdy).measurable).congr
      (ae_of_all _ fun t ↦ (hinteg_eq z hz t).symm)
  have hcol_eq (z : CriticalEmbedding.E n) (hz : z ∈ P_window) :
      N.primaryColumn z ν_rad (mark_rad z) = N.primaryColumn z ν_ang (mark_ang z) := by
    change (∫ t, N.primaryIntegrand z (mark_rad z t) ∂ν_rad) =
      ∫ t, N.primaryIntegrand z (mark_ang z t) ∂ν_ang
    have h1 := hint_ang_ball z (hP_sub_ball hz)
    change Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t)) ν_ang at h1
    rw [← hproj_law] at h1 ⊢
    rw [integral_map (nativeRadialAngularKey_continuous Bdy).measurable.aemeasurable h1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun t ↦ hinteg_eq z hz t)
  let P_slot : MaterialHaarRoom (nativeRadialLaws laws) (nativeRadialBodies bodies) N y :=
    { count := 1
      positiveCount := Nat.one_pos
      sheet := fun _ ↦ baseₗ
      arity := fun _ ↦ cell.d + 1
      mark := fun _ ↦ mark_rad
      graph := P_graph
      coordinates := P_coords
      window := P_window
      openWindow := P_open
      atCenter := P_atCenter
      basis := eb
      samplingRadius := a
      radius_pos := ha_pos
      original := fun _ ↦ field_rad
      inGraph := P_inGraph
      inDomain := P_inDomain
      mass := fun _ ↦ hmass_rad
      integrable := fun z hz _ ↦ hint_rad z hz
      regular := fun _ ↦ (hreg_ang_ball.mono hP_sub_ball).congr hcol_eq }
  let t_0 : nativeRadialBody Bdy := ⟨L_sp.symm (u_ang, s_rad), by
    change L_sp (L_sp.symm (u_ang, s_rad)) ∈ Bdy ×ˢ nativeRadialInterval
    rw [L_sp.apply_symm_apply]
    exact ⟨hu_mem, hs_mem⟩⟩
  have ht0_ang : (nativeRadialAngularKey Bdy t_0).val = u_ang := by
    simp [nativeRadialAngularKey, t_0, L_sp]
  have ht0_rad : (L_sp t_0.val).2 = s_rad := by simp [t_0, L_sp]
  have hα_eq : α_of t_0 = α := by simp only [α_of, ht0_rad, α]
  have hα_pos : 0 < α := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha_pos.le (by linarith [hs_mem.1]))
  have hgain_ne : radialGroundGain n α / α ≠ 0 := (div_pos (radialGroundGain_pos n hα_pos) hα_pos).ne'
  have hpt_rad_base : frozen_mean_point (N := N) cell stem (val_ang c t_0) = pt_cell := by
    simp only [frozen_mean_point, val_ang, ht0_ang, pt_cell, rawJet, offset, field_ang]
  have hfreq_slot_eq :
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • src.chart (1, cell.angle pt_cell) := by
    change radialFactor (ptMap (eval_rad c t_0)) •
      src.chart (1, cell.angle (frozen_mean_point (N := N) cell stem (radialBasePoint (ptMap (eval_rad c t_0))))) = _
    rw [hfac_rad, hbase_rad, hpt_rad_base, hα_eq]
  have hratio_slot_eq : P_slot.fieldRatio 0 c t_0 =
      nativePhysicalRatio N.stress met eb (N.row c) (fderiv ℝ N.row c)
        (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell) (cell.hessian pt_cell) := by
    have hcol_at := (hcol_rad (ptMap (eval_rad c t_0)) (hinside_rad c hc t_0)).2
    have h1 : P_slot.fieldRatio 0 c t_0 =
        nativePhysicalRatio N.stress (N.metric c) eb (N.row c) (fderiv ℝ N.row c)
          (field_ang.frequency (val_ang c t_0)) (field_ang.angular.right (val_ang c t_0))
          (field_ang.angular.left (val_ang c t_0)) (field_ang.angular.hessian (val_ang c t_0)) := by
      simpa only [MaterialHaarRoom.fieldRatio, P_slot, field_rad, eval_rad, hbase_rad] using hcol_at
    rw [h1, hmet_c]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hright_eq :
      (P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        fun l : Fin 2 ↦ (radialGroundGain n α / α) • cell.right pt_cell l := by
    change R_ang.right (ptMap (eval_rad c t_0)) = _
    rw [(hframes_rad (ptMap (eval_rad c t_0))).1, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hleft_eq :
      (P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        fun l : Fin 2 ↦ (radialGroundGain n α / α)⁻¹ • cell.left pt_cell l := by
    change R_ang.left (ptMap (eval_rad c t_0)) = _
    rw [(hframes_rad (ptMap (eval_rad c t_0))).2, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hhess_eq :
      (P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • cell.hessian pt_cell := by
    change R_ang.hessian (ptMap (eval_rad c t_0)) = _
    rw [hhess_rad, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hpair_eq :
      nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)) =
      ((nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1,
       α • (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2) := by
    rw [hmet_c, hfreq_slot_eq, hright_eq, hleft_eq]
    exact native_pair_radial N.stress met eb (N.row c) (fderiv ℝ N.row c)
      (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)
      α (radialGroundGain n α / α) hgain_ne
  have hphys_slot := (P_slot.original 0).angular.physical
    (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)
    ((P_slot.original 0).inside c hc t_0)
  have hcorank :
      Module.finrank ℝ (mixedStressPencil N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).ker = 2 := by
    rw [hfreq_slot_eq]
    have hsm : mixedStressPencil N.stress (N.row c) (α • src.chart (1, cell.angle pt_cell)) =
        α • mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell)) := by
      ext v q; simp [mixedStressPencil, mixedStressCovector, map_smul, smul_eq_mul]
    have hker_eq : (α • mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell))).ker =
        (mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell))).ker := by
      ext v; simp [LinearMap.mem_ker, smul_eq_zero, hα_pos.ne']
    rw [hsm, hker_eq]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hinc, _⟩ := hworks_ball c (hP_sub_ball hc)
    have hpt_in : pt_cell ∈ cell.guard := by
      have hi := hinside_ang c hc ⟨u_ang, hu_mem⟩
      simpa only [G_ang, frozen_purchased_angular_field, frozen_mean_point, pt_cell, rawJet, offset] using hi.2
    obtain ⟨hdom, _, hiff⟩ := hinc pt_cell hpt_in
    exact ((hiff (cell.angle pt_cell) hdom).mpr rfl).1
  have hfinK : Module.finrank ℝ (N.row c).ker = n := by
    have h1 := ((P_slot.graph.fiberEquiv c (P_slot.inGraph hc)).symm.trans P_slot.coordinates).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ (CriticalEmbedding.E n) = n := finrank_euclideanSpace_fin
    linarith
  have hT_spec :=
    mixedStressRangeSection_spec_of_nativePhysicalSampleAt N.stress (N.metric c) P_slot.basis
      (N.row c) (fderiv ℝ N.row c)
      ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      hfinK hcorank hphys_slot
  have hT_norm : ∀ r_d : StrongDual ℝ (N.row c).ker,
      ‖mixedStressRangeSection N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)) r_d‖ ≤
        B_comp * ‖r_d‖ := by
    intro r_d
    have h1 := (mixedStressRangeSection N.stress (N.row c)
      ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).le_opNorm r_d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg r_d))
    rw [hfreq_slot_eq]
    exact hbd_slot.2.2.2.2.2.2.2
  have hgram_slot :
      let field := P_slot.original 0
      let pt := (c, field.offset c + P_slot.samplingRadius • t_0.val)
      let pair := nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c)
        (fderiv ℝ N.row c) (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
      (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
        (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram := by
    have h1 := ordinaryGramPrice_le_gramPriceMajorant
      ((P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      (nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).1
      (nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).2
      hphys_slot.2.2.1 hphys_slot.2.2.2.1 hphys_slot.2.2.2.2.1
    refine h1.trans ?_
    rw [hpair_eq]
    have hsc : phaseRowGram
        (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1
        (α • (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2) =
        α • phaseRowGram
          (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
            (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1
          (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
            (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2 := by
      unfold phaseRowGram
      simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_sub, smul_comm]
    rw [hsc]
    exact hbd_slot.2.2.2.2.2.2.1
  have hcond : RadialSlotConditioningData P_slot 0 c hc t_0 ε floor cap_ang B_gram B_comp B_left :=
    { std := rfl
      hsep := hratio_slot_eq.symm ▸ hsep
      hgauss := by
        rw [hhess_eq]
        exact ⟨hbd_slot.1, hbd_slot.2.1, hbd_slot.2.2.1⟩
      hcorank := hcorank
      hgram := hgram_slot
      T_comp := mixedStressRangeSection N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      hT_spec := hT_spec
      hT_norm := hT_norm
      hleft := by rw [hleft_eq]; exact hbd_slot.2.2.2.2.2.1 }
  refine ⟨P_slot, t_0, rfl, rfl, rfl, hfreq_slot_eq, hratio_slot_eq, ⟨hcond⟩, ?_, ?_⟩
  · rw [hfreq_slot_eq]; exact hbd_slot.2.2.2.1
  · rw [hright_eq]; exact hbd_slot.2.2.2.2.1

/-- **UNCONDITIONAL `RadialSlotConditioningData` DISCHARGE (`slotInverseConditioning_of_halfRadius_radial_room_trace`)**:
Given:
- `cbk` at radius `r > 0`, `book := halfRadiusTemplates cbk hr` at radius `r / 2`, `bank : book.Anchors δ₁ hδ hsmall`,
- any reached radial room `R : OriginalSpatialSiteRoom` with `trace : OriginalRadialRoomTrace bank R true`,
- `paid : PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) ord R.packet.window t_row B_row I_row`,
- any slot `j_R : Fin R.packet.count`, center `c ∈ R.packet.window`, draw `θ : R.packet.sheetBody j_R`,
  and Joint-LLL spectral separation `hsep : SpectralSeparated (R.packet.fieldRatio j_R c θ) ε`,

constructs an explicit 1-slot `MaterialHaarRoom` `P_slot` on `R.normal` (`window = R.packet.window`,
`basis = eb`, `samplingRadius = R.packet.samplingRadius`) and draw `t_0` such that:
1. `(P_slot.original 0).frequency (c, off_0 c + a • t_0.val) = (R.packet.original j_R).frequency (c, off c + a • θ.val)`,
2. `P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio j_R c θ`,
3. `RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε floor cap_ang B_gram B_comp B_left`,
4. `‖(P_slot.original 0).frequency ...‖ ≤ freq` and `‖(P_slot.original 0).angular.right ...‖ ≤ Bβ`! -/
theorem slotInverseConditioning_of_halfRadius_radial_room_trace
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ_ang : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε₀ δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ_ang d ds ε₀ δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {names : Fin (criticalDim n - n) ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis laws bodies r)
    (hr : 0 < r)
    (cp : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × StressCoordinateModel n ↦
        nominalShape (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (ca : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × StressCoordinateModel n ↦
        nominalJet (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (isHaar : ∀ i l k, (laws i l k).IsAddHaarMeasure)
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (massPos : ∀ i l k, 0 < laws i l k (bodies i l k))
    (I_row : ℝ) (hI0 : 0 ≤ I_row) :
    let book := halfRadiusTemplates cbk hr
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ floor cap_ang freq Bβ B_left B_gram B_comp : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧ 0 < B_gram ∧ 0 < B_comp ∧
      ∀ {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ r / 2}
        (bank : book.Anchors δ₁ hδ hsmall)
        {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {a : ℝ}
        (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ met
          (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) a xm)
        (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
        {ord : ℕ} {t_row B_row : ℝ}
        (paid : PurchasedNormalRowBounds R.normal met ord R.packet.window t_row B_row I_row)
        (j_R : Fin R.packet.count) (c : CriticalEmbedding.E n) (hc : c ∈ R.packet.window)
        (θ : nativeRadialBodies (bodies i) (R.packet.sheet j_R) (R.packet.arity j_R))
        {ε : ℝ}, 0 < ε →
        Endpoint.SpectralSeparated (R.packet.fieldRatio j_R c θ) ε →
        ∃ (P_slot : MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) R.normal R.center)
          (t_0 : nativeRadialBodies (bodies i) (P_slot.sheet 0) (P_slot.arity 0))
          (hwin : P_slot.window = R.packet.window),
          P_slot.basis = eb ∧
          P_slot.samplingRadius = R.packet.samplingRadius ∧
          (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
            (R.packet.original j_R).frequency (c, (R.packet.original j_R).offset c + R.packet.samplingRadius • θ.val) ∧
          P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio j_R c θ ∧
          Nonempty (RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε
            floor cap_ang B_gram B_comp B_left) ∧
          ‖(P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ freq ∧
          ‖(P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ Bβ := by
  classical
  intro book met eb
  have hmet_pos : ∀ w : StressCoordinateModel n, w ≠ 0 → 0 < met w w :=
    registeredStressCoordinateMetric_positive n
  obtain ⟨floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp,
      hfl, hcap, hfr, hbb, hbl, hbg, hbc, hbook_bd⟩ :=
    exists_prestate_book_slot_conditioning_bounds cbk hr hmet_pos cp ca compact I_row hI0
  refine ⟨floor, cap_ang, freq, Bβ, B_left, B_gram, B_comp, hfl, hcap, hfr, hbb, hbl, hbg, hbc, ?_⟩
  intro δ₁ hδ hsmall bank i site xm a R trace ord t_row B_row paid j_R c hc θ ε _hε hsep
  obtain ⟨y, N, P, hx, stamp, kernel, frames, menu, receipt, labels, hcenter, hnormal,
      _, hwin_eq, _, _, hfields⟩ := trace
  subst hcenter
  subst hnormal
  obtain ⟨j, rfl⟩ := labels.surjective j_R
  obtain ⟨hrec_ne⟩ := receipt.1
  have hreg_win := receipt.2.1
  obtain ⟨read, _, _, hratio_whole, _⟩ := hfields j
  have hcP : c ∈ P.window := hwin_eq ▸ hc
  let l_idx : bank.Label i true := (menu.index j).val
  let fz : book.Address i true := bank.frozen l_idx
  obtain ⟨obs, hobs_mem, hreg_dist⟩ := hreg_win j
  let live : book.Address i true := bank.matched l_idx obs hobs_mem
  let T_tmpl := book.template i true fz.room
  let cell := T_tmpl.cell fz.center
  let src := T_tmpl.source fz.center.val
  let baseₗ := fz.haarSheet (registry := book)
  let Bdy := bodies i baseₗ cell.d
  let box := hrec_ne.box j
  have hP_sub_ball : P.window ⊆ Metric.ball y (hrec_ne.radius j) :=
    ((hrec_ne.contains_iff bank hx stamp kernel frames P.window).mp Subset.rfl).2.2 j
  obtain ⟨_, _, hpaidScale, _, hop_guard, hsm_guard, _⟩ := T_tmpl.paid fz.center
  have ha_pos : 0 < P.samplingRadius := P.radius_pos
  have ha_le_half : P.samplingRadius ≤ r / 2 := menu.radius.le.trans menu.scale_le
  have ha_scale : P.samplingRadius ≤ cell.scale := ha_le_half.trans hpaidScale
  let stem := (fz.mark, fz.action)
  let rawJet := frozen_mean_jet R.normal stem
  have hstressEq : R.normal.stress = j₀ := R.tensor_eq
  have hmetEq : ∀ z, R.normal.metric z = met := fun z ↦ congrFun R.metric_eq z
  let mark_ang : CriticalEmbedding.E n → Bdy → MeanAngularMark n :=
    OriginalTerminalTemplates.Address.haarMarkAtScale (registry := book) (addr := fz) (N := R.normal)
      P.samplingRadius
  have hmark_ang (z : CriticalEmbedding.E n) (t : Bdy) :
      let jet := frozen_mean_jet R.normal stem z
      let node := (jet, cell.sectionPoint jet + P.samplingRadius • t.val)
      let damp := markHessianForm (cell.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      mark_ang z t = R.normal.complexColumnMark z (src.chart (1, cell.angle node))
        (cell.right node 0) (cell.right node 1) (nativeGaussianMass damp) := by
    dsimp only [mark_ang, OriginalTerminalTemplates.Address.haarMarkAtScale]
    simp only [one_mul, mul_one]
  obtain ⟨hmass_ang, _, hreg_ang_ball, hint_ang_ball⟩ :=
    fz.haar_gaussian_field_with_pair_at_scale (registry := book) (N := R.normal)
      hmet_pos hstressEq (isHaar i) (compact i) (massPos i)
      y (hrec_ne.direction j) (hrec_ne.radius j) box P.samplingRadius ha_pos ha_le_half
  -- Map the draw `θ` into `(u_ang, s_rad)`
  let draw := read.symm θ
  let key := nativeRadialAngularKey _ draw
  let u_ang : NativeMarkSource 96 cell.d := menu.sourceAngle bank hx stamp kernel frames j key.val
  have hu_mem : u_ang ∈ Bdy := menu.sourceAngle_maps bank hx stamp kernel frames j key.property
  let s_rad : ℝ := (nativeRadialSourceSplit (P.arity j) draw.val).2
  have hs_mem : s_rad ∈ nativeRadialInterval := draw.property.2
  let α := 1 + P.samplingRadius * (s_rad + 1 / 2)
  have hα_in : α ∈ Icc (1 : ℝ) (1 + r / 2) := by
    have hlo : -(1 / 2 : ℝ) ≤ s_rad := hs_mem.1
    have hhi : s_rad ≤ 1 / 2 := hs_mem.2
    constructor <;> nlinarith [ha_pos, ha_le_half]
  -- Apply pre-state book conditioning bounds at `live`!
  have hraw_dist : _root_.dist (rawJet c) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
    (hreg_dist c hcP).le
  have hraw_inv : ∃ R_inv : CriticalEmbedding.E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
      (rawJet c).2.1.comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)) ∧
        ‖R_inv‖ ≤ I_row := by
    refine ⟨metricRowRightInverse met (R.normal.row c), ?_, (paid.1 c hc).2.2.1⟩
    exact ContinuousLinearMap.ext fun w ↦ (paid.1 c hc).2.1 w
  have hbd_slot := hbook_bd i true live (rawJet c) hraw_dist hraw_inv
    P.samplingRadius ⟨ha_pos.le, ha_le_half⟩ u_ang hu_mem α hα_in
  -- Spectral separation transfers directly from `R.packet.fieldRatio` to `fz.ordinaryRatio`
  have hratio_R : R.packet.fieldRatio (labels j) c θ =
      nativePhysicalRatio j₀ met eb (R.normal.row c) (fderiv ℝ R.normal.row c)
        (src.chart (1, cell.angle (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)))
        (cell.right (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang))
        (cell.left (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang))
        (cell.hessian (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)) := by
    rw [hratio_whole.1 c hcP θ, menu.fieldRatio_eq bank hx stamp kernel frames j c (hmetEq c)]
    rfl
  obtain ⟨P_slot, t_0, hwin_P, hbasis_eq, hrad_P, hfreq_slot_eq, hratio_slot_eq, ⟨hcond_P⟩, hfreq_bd, hright_bd⟩ :=
    radialSlotRoom_of_address_box R.normal hstressEq cell src stem (laws i) (bodies i) baseₗ
      (isHaar i baseₗ cell.d) (compact i baseₗ cell.d) y (hrec_ne.radius j) box.1 box.2.1
      hop_guard hsm_guard (fun z hz ↦ (box.2.2 z hz).1)
      P.window P.openWindow P.atCenter P.graph P.coordinates P.inGraph P.inDomain hP_sub_ball
      P.samplingRadius ha_pos ha_scale mark_ang hmark_ang hmass_ang hreg_ang_ball
      (fun z hz ↦ (hint_ang_ball z hz).1) c hcP (hmetEq c) u_ang hu_mem s_rad hs_mem
      (hratio_R ▸ hsep) hbd_slot
  have hwin : P_slot.window = R.packet.window := hwin_P.trans hwin_eq.symm
  have hrad_eq : P_slot.samplingRadius = R.packet.samplingRadius := by
    have h1 := menu.radius
    have h2 : R.packet.samplingRadius = a := R.sample_eq
    exact hrad_P.trans (h1.trans h2.symm)
  have hfreq_match :
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        (R.packet.original (labels j)).frequency
          (c, (R.packet.original (labels j)).offset c + R.packet.samplingRadius • θ.val) := by
    have h1 := hratio_whole.2.2 c hcP θ
    have h2 := menu.sheet_gaussian_at_shift bank hx stamp kernel frames j c (hmetEq c) P.samplingRadius key.val 1
    have hold_freq : (P.original j).frequency (c, (P.original j).offset c + P.samplingRadius • key.val) =
        src.chart (1, cell.angle (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)) := by
      simpa only [MaterialHaarRoom.sheetPolynomial, one_smul] using congrArg Prod.fst h2
    rw [h1, hold_freq, hfreq_slot_eq]
  have hratio_match : P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio (labels j) c θ :=
    hratio_slot_eq.trans hratio_R.symm
  refine ⟨P_slot, t_0, hwin, hbasis_eq, hrad_eq, hfreq_match, hratio_match, ?_, hfreq_bd, hright_bd⟩
  exact ⟨hcond_P⟩

end RadialRoomTraceConditioning

end CriticalEmbedding.Feedback.Neon2SlotConditioningClosure
end
