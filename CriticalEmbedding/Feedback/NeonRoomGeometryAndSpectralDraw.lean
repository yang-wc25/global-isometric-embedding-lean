import CriticalEmbedding.Feedback.NeonVisibleBlanksAndRooms
import CriticalEmbedding.Feedback.PhysicalGridGeometry
import CriticalEmbedding.NewBatch07.Sublevel.CoefficientSublevel
import CriticalEmbedding.Coefficients.NativeFrozenMaterialRows

/-! # Neon Room Geometry and Unconditional Spectral-Separation Draw

This module discharges **BOTH** remaining geometric obligations (#1 and #3) of
`NeonVisibleBlanksAndRooms.exists_pre_par_visible_blanks_of_primary_draw_rooms`,
without any `AbsoluteEndpointThreshold` or `NativeSmoothedShapeElection` imports,
zero `maxHeartbeats` overrides, and `set_option autoImplicit false`:

* **Part A — Unconditional Sequential Room-Constant Spectral-Separation Draw (`fee = 0`)
  (Discharging Obligation #3)**:
  1. `materialGridCenterMatrix_linear`: exact `ℝ`-linearity of `ξ ↦ materialGridCenterMatrix ... ξ`.
  2. `pencil_det_slice_polynomial`: for any linear matrix pencil `L : Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ`,
     `t ↦ (L (c • (t • v) + η)).det` is a univariate polynomial of degree `≤ n` with leading
     degree-`n` coefficient `c ^ n * (L v).det` (independent of `η`).
  3. `exists_good_slice_parameter_of_finite_words`: quantitative 1D sublevel exclusion on
     `Icc (-value) value` via `NewBatch07.Sublevel.volume_le_rpow_of_poly_coeff_floor` and finite
     subadditivity (zero Fubini / multivariate Haar / Lovász Local Lemma needed!).
  4. `card_visible_words_containing_le`: every fixed anchor `a` lies in at most
     `9 * (1 + 2 * Z.card) ^ 3` signed words `full : Key →₀ ℤ` with `full.support ⊆ Z` and
     `∑ |full b| ≤ 4`.
  5. `exists_sequential_constant_spectral_draw`: total-function `Function.update` induction over
     `Key` choosing the anchor of each word to be its maximum index in a linear order, yielding a
     constant covector draw `ξ : Key → Cov` (`‖ξ a‖ ≤ value`, `fee = 0`) separating every visible
     2..4-letter word `full` above `τ`.
  6. `pricedGridParameters_nine_sq_gap`: proves unconditionally that `par := pricedGridParameters ...`
     satisfies `9 * (n : ℝ) ^ 2 * par.β < par.η` whenever `2 * (n : ℝ) ≤ (cost.primaryCount.loss : ℝ)`
     (which holds automatically for `samplingGridCountRate` via `samplingGridCountRate_spatial`,
     even with an empty `Test` menu!).
  7. `historyVisibleZone_card_bound`, `band_coeff_bounds_of_word`,
     `exists_point_pencil_nondegeneracy_of_room_center`, and
     `exists_room_constant_spectral_draw_at_reached_site`: full reached-site constant spectral draw
     with `fee = 0`, discharging Obligation #3 from room-center non-degeneracy alone.

* **Part B — Per-Room `NormalMeanChart` & `PurchasedNormalRowBounds` at `tRad = 33 * h^(e/2 - e/640)`
  (Discharging Obligation #1)**:
  8. `isCompact_boundedRightInverse_rows` and `exists_compact_fullMetricRowJetPrice_ball`:
     self-contained compactness + smoothness perturbation theorem producing pre-state
     `(δ₁, inverseCost)` such that every row within `δ₁` of a bounded-right-inverse center row
     satisfies `FullMetricRowJetPrice met (order + 513) inverseCost` (including surjectivity).
  9. `frozenRoomNormalMeanChart`: explicit construction of `NormalMeanChart S k base.reference (base.chart o) base.σ`
     on `ball c tRad` from a frozen normal frame `U : E k →L[ℝ] Y`.
  10. `exists_frozen_room_normal_chart_and_purchased_rows` &
      `exists_frozen_room_normal_chart_of_low_incoming_exponent`:
      pre-state construction of `(N, PurchasedNormalRowBounds)` on `ball c tRad` (both at `min tRad (1/2)`
      and `128 * u`) plus `PhysicalSourceRowGeometry` on `ball c (8 * u)` from reached-site
      `PhysicalCorrectionOrderAt` + `PhysicalIterationStandard`.

* **Part C — Unified Round 5 Master Bridge**:
  11. `exists_pre_par_visible_blanks_of_frozen_normal_rooms`: wires Parts A + B directly into Round 4's
      `exists_pre_par_visible_blanks_of_primary_draw_rooms`, eliminating BOTH Obligations #1 and #3
      with zero `par ↔ (rates, cost)` circularity and zero `mesh = √(h^e)` mismatch!
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace CriticalEmbedding.Convergence

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem norm_fderiv_const_le_zero_div {n : ℕ}
    {c : StrongDual ℝ (CriticalEmbedding.E n)} {q₀ : CriticalEmbedding.E n} {u : ℝ} :
    ‖fderiv ℝ (fun _ : CriticalEmbedding.E n ↦ c) q₀‖ ≤ (0 : ℝ) / u := by
  rw [(hasFDerivAt_const c q₀).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (by rw [zero_div]) fun x ↦ by
    rw [zero_apply, norm_zero, zero_div, zero_mul]

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MaterialHaarRoom
open CriticalEmbedding.NewBatch07.Sublevel

/-! ## Part A: Pure Algebraic & 1D Sublevel Sequential Spectral-Separation Engine -/

section AlgebraicAndSliceEngine

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- `ξ ↦ materialGridCenterMatrix tensor dual basis B e ξ` as an explicit `ℝ`-linear map
into `Matrix J J ℝ`. -/
def materialGridCenterMatrix_linear
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ Cov) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (e : B.ker ≃ₗᵢ[ℝ] F) :
    Cov →ₗ[ℝ] Matrix J J ℝ where
  toFun := materialGridCenterMatrix tensor dual basis B e
  map_add' ξ₁ ξ₂ := by
    ext k l
    change coordinatePencilOperator tensor (Complex.reCLM.comp (Complex.ofRealCLM.comp (ξ₁ + ξ₂)))
        (B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (dual l) (basis k) =
      coordinatePencilOperator tensor (Complex.reCLM.comp (Complex.ofRealCLM.comp ξ₁))
        (B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (dual l) (basis k) +
      coordinatePencilOperator tensor (Complex.reCLM.comp (Complex.ofRealCLM.comp ξ₂))
        (B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (dual l) (basis k)
    simp only [coordinatePencilOperator_apply, mixedStressCovector_apply,
      ContinuousLinearMap.comp_apply, add_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]
  map_smul' r ξ := by
    ext k l
    change coordinatePencilOperator tensor (Complex.reCLM.comp (Complex.ofRealCLM.comp (r • ξ)))
        (B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (dual l) (basis k) =
      r * coordinatePencilOperator tensor (Complex.reCLM.comp (Complex.ofRealCLM.comp ξ))
        (B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (dual l) (basis k)
    simp only [coordinatePencilOperator_apply, mixedStressCovector_apply,
      ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

@[simp]
theorem materialGridCenterMatrix_linear_apply
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ Cov) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (e : B.ker ≃ₗᵢ[ℝ] F) (ξ : Cov) :
    materialGridCenterMatrix_linear tensor dual basis B e ξ =
      materialGridCenterMatrix tensor dual basis B e ξ := rfl

private theorem prod_linear_poly_deg_and_coeff {I : Type*} (s : Finset I) (a b : I → ℝ) :
    let p : Polynomial ℝ := ∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)
    p.natDegree ≤ s.card ∧ p.coeff s.card = ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    intro p
    have hp : p = (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) *
        ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) :=
      Finset.prod_insert hi
    set q : Polynomial ℝ := ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)
    have hlin_deg : (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    constructor
    · rw [hp, Finset.card_insert_of_notMem hi]
      refine Polynomial.natDegree_mul_le.trans ?_
      have hsum : (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).natDegree + q.natDegree ≤
          1 + s.card := Nat.add_le_add hlin_deg ih.1
      omega
    · rw [hp, Finset.card_insert_of_notMem hi, Finset.prod_insert hi, add_mul,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
      have hzero : q.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1)
      rw [hzero, mul_zero, zero_add, ih.2]

/-- Along any 1D affine slice `t ↦ c • (t • v) + η` in `Cov`, the determinant of a linear
matrix pencil `L : Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ` is a univariate polynomial of degree `≤ n`
whose degree-`n` coefficient equals `c ^ n * (L v).det`, completely independent of `η`. -/
theorem pencil_det_slice_polynomial
    (L : Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v η : Cov) (c : ℝ) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ n ∧
      (∀ t : ℝ, P.eval t = (L (c • (t • v) + η)).det) ∧
      P.coeff n = c ^ n * (L v).det := by
  let Mpoly : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    fun i j ↦ Polynomial.C (L η i j) + Polynomial.C (c * L v i j) * Polynomial.X
  refine ⟨Mpoly.det, ?_, ?_, ?_⟩
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (prod_linear_poly_deg_and_coeff (Finset.univ : Finset (Fin n))
        (fun i ↦ L η (σ i) i) (fun i ↦ c * L v (σ i) i)).1
  · intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, Mpoly,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hterm (σ : Equiv.Perm (Fin n)) :
        (Equiv.Perm.sign σ • ∏ i : Fin n, Mpoly (σ i) i).coeff n =
          Equiv.Perm.sign σ • ∏ i : Fin n, (c * L v (σ i) i) := by
      have hprod := (prod_linear_poly_deg_and_coeff (Finset.univ : Finset (Fin n))
        (fun i ↦ L η (σ i) i) (fun i ↦ c * L v (σ i) i)).2
      simp only [Finset.card_univ, Fintype.card_fin] at hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp only [hs, one_smul]
        exact hprod
      · simp only [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
        rw [hprod]
    simp_rw [hterm]
    have hdet_eq : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (c * L v (σ i) i)) =
        (c • L v).det := by
      rw [Matrix.det_apply]
      rfl
    rw [hdet_eq, Matrix.det_smul, Fintype.card_fin]

/-- Quantitative 1D sublevel exclusion on `Icc (-value) value ⊆ ℝ` via
`NewBatch07.Sublevel.volume_le_rpow_of_poly_coeff_floor` and finite subadditivity.
Produces a single slice parameter `t ∈ Icc (-value) value` simultaneously avoiding the
`τ`-sublevel of all finitely many shifted slices `(c w, η w)` in `W`. -/
theorem exists_good_slice_parameter_of_finite_words
    {I : Type*} (hn : 0 < n)
    (L : Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : Cov)
    {value δ₀ c_min τ : ℝ} (hval : 0 < value) (hδ : 0 < δ₀) (hc : 0 < c_min) (hτ : 0 ≤ τ)
    (hfloor : δ₀ ≤ |(L v).det|)
    (W : Finset I) (c : I → ℝ) (η : I → Cov)
    (hcoeff : ∀ w ∈ W, c_min ≤ |c w|)
    (hsmall : (W.card : ℝ) * ((coefficientLengthConstant n value / δ₀) ^ ((n : ℝ)⁻¹) *
      (τ ^ ((n : ℝ)⁻¹) / c_min)) < 2 * value) :
    ∃ t ∈ Icc (-value) value, ∀ w ∈ W, τ < |(L (c w • (t • v) + η w)).det| := by
  let B : I → Set ℝ := fun w ↦ {t ∈ Icc (-value) value | |(L (c w • (t • v) + η w)).det| ≤ τ}
  let bad : Set ℝ := ⋃ w ∈ W, B w
  let singleVol : ℝ := (coefficientLengthConstant n value / δ₀) ^ ((n : ℝ)⁻¹) *
    (τ ^ ((n : ℝ)⁻¹) / c_min)
  have hsingleVol_nn : 0 ≤ singleVol := by
    have hK := coefficientLengthConstant_pos n hval.le
    positivity
  have hB_le : ∀ w ∈ W, volume (B w) ≤ ENNReal.ofReal singleVol := by
    intro w hw
    obtain ⟨P, hdeg, heval, hlead⟩ := pencil_det_slice_polynomial L v (η w) (c w)
    have hc_pow : c_min ^ n * δ₀ ≤ |P.coeff n| := by
      rw [hlead, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ hc.le (hcoeff w hw) n) hfloor hδ.le
        (pow_nonneg (abs_nonneg _) n)
    have hmeas := volume_le_rpow_of_poly_coeff_floor (k := n) P hdeg hn hval.le
      (mul_pos (pow_pos hc n) hδ) hτ hc_pow (S := B w) (fun t ht ↦ by
        refine ⟨abs_le.mpr ht.1, ?_⟩
        rw [heval t]
        exact ht.2)
    refine hmeas.trans_eq ?_
    congr 1
    have hK_nn : 0 ≤ coefficientLengthConstant n value / δ₀ :=
      div_nonneg (coefficientLengthConstant_pos n hval.le).le hδ.le
    have hpow_pos : 0 < c_min ^ n := pow_pos hc n
    have hdiv_eq : coefficientLengthConstant n value / (c_min ^ n * δ₀) =
        (coefficientLengthConstant n value / δ₀) * (c_min ^ n)⁻¹ := by
      field_simp [hδ.ne', hpow_pos.ne']
    rw [hdiv_eq, Real.mul_rpow hK_nn (inv_nonneg.mpr hpow_pos.le),
      Real.inv_rpow hpow_pos.le, ← Real.rpow_natCast c_min n,
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    dsimp only [singleVol]
    ring
  have hbad_le : volume bad ≤ ENNReal.ofReal ((W.card : ℝ) * singleVol) := by
    calc
      volume bad ≤ ∑ w ∈ W, volume (B w) := measure_biUnion_finset_le W B
      _ ≤ ∑ _w ∈ W, ENNReal.ofReal singleVol := Finset.sum_le_sum hB_le
      _ = (W.card : ℝ≥0∞) * ENNReal.ofReal singleVol := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((W.card : ℝ) * singleVol) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbad_lt : volume bad < volume (Icc (-value) value) := by
    have hIcc : volume (Icc (-value) value) = ENNReal.ofReal (2 * value) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [hIcc]
    exact hbad_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hval])).mpr hsmall)
  have hnot_sub : ¬ Icc (-value) value ⊆ bad := fun hsub ↦
    (not_lt_of_ge (measure_mono hsub)) hbad_lt
  obtain ⟨t, ht_in, ht_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨t, ht_in, fun w hw ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact ht_not (Set.mem_biUnion hw ⟨ht_in, hle⟩)

private theorem int_abs_cast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg z.natAbs)]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg z.natAbs)]

private def signedStepTerm {Key : Type*} (Z : Finset Key)
    (step : Option (Bool × ↥Z)) : Key →₀ ℤ :=
  match step with
  | none => 0
  | some (true, b) => Finsupp.single b.1 1
  | some (false, b) => Finsupp.single b.1 (-1)

private theorem exists_steps_of_sum_natAbs_le {Key : Type*} [DecidableEq Key]
    (Z : Finset Key) :
    ∀ (m : ℕ) (g : Key →₀ ℤ),
      g.support ⊆ Z → (∑ b ∈ g.support, (g b).natAbs) ≤ m →
      ∃ steps : Fin m → Option (Bool × ↥Z), g = ∑ i : Fin m, signedStepTerm Z (steps i) := by
  intro m
  induction m with
  | zero =>
    intro g _ hsum
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext b
    by_contra hne
    have hb : b ∈ g.support := Finsupp.mem_support_iff.mpr hne
    have hpos : 0 < (g b).natAbs := Int.natAbs_pos.mpr hne
    have hle : (g b).natAbs ≤ ∑ x ∈ g.support, (g x).natAbs :=
      Finset.single_le_sum (f := fun x ↦ (g x).natAbs) (fun _ _ ↦ Nat.zero_le _) hb
    omega
  | succ m ih =>
    intro g hZ hsum
    by_cases hg : g = 0
    · refine ⟨fun _ ↦ none, ?_⟩
      simp [hg, signedStepTerm]
    · have hne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
      obtain ⟨b₀, hb₀⟩ := hne
      have hb₀_ne : g b₀ ≠ 0 := Finsupp.mem_support_iff.mp hb₀
      let sg : Bool := decide (0 < g b₀)
      let unit : Key →₀ ℤ := signedStepTerm Z (some (sg, ⟨b₀, hZ hb₀⟩))
      let g' : Key →₀ ℤ := g - unit
      have hunit_apply : unit b₀ = if 0 < g b₀ then 1 else -1 := by
        dsimp only [unit, signedStepTerm, sg]
        by_cases hpos : 0 < g b₀
        · simp [hpos]
        · simp [hpos]
      have hunit_ne : ∀ b, b ≠ b₀ → unit b = 0 := by
        intro b hneq
        dsimp only [unit, signedStepTerm, sg]
        by_cases hpos : 0 < g b₀
        · simp [hpos, Finsupp.single_eq_of_ne hneq]
        · simp [hpos, Finsupp.single_eq_of_ne hneq]
      have hg'_at : (g' b₀).natAbs + 1 = (g b₀).natAbs := by
        change (g b₀ - unit b₀).natAbs + 1 = (g b₀).natAbs
        rw [hunit_apply]
        by_cases hpos : 0 < g b₀
        · simp only [hpos, ↓reduceIte]
          omega
        · simp only [hpos, ↓reduceIte]
          omega
      have hg'_other : ∀ b, b ≠ b₀ → g' b = g b := by
        intro b hneq
        change g b - unit b = g b
        rw [hunit_ne b hneq, sub_zero]
      have hsupp' : g'.support ⊆ g.support := by
        intro b hb
        by_cases hEq : b = b₀
        · rwa [hEq]
        · rw [Finsupp.mem_support_iff] at hb ⊢
          rwa [← hg'_other b hEq]
      have hsum' : ∑ b ∈ g'.support, (g' b).natAbs ≤ m := by
        have hsum_on_g : ∑ b ∈ g'.support, (g' b).natAbs = ∑ b ∈ g.support, (g' b).natAbs := by
          refine Finset.sum_subset hsupp' (fun b _ hnot ↦ ?_)
          rw [Finsupp.notMem_support_iff.mp hnot, Int.natAbs_zero]
        rw [hsum_on_g, ← Finset.add_sum_erase g.support (fun b ↦ (g' b).natAbs) hb₀]
        have herase : ∑ b ∈ g.support.erase b₀, (g' b).natAbs =
            ∑ b ∈ g.support.erase b₀, (g b).natAbs :=
          Finset.sum_congr rfl fun b hb ↦ by rw [hg'_other b (Finset.ne_of_mem_erase hb)]
        rw [herase]
        have hsplit : (g b₀).natAbs + ∑ b ∈ g.support.erase b₀, (g b).natAbs =
            ∑ b ∈ g.support, (g b).natAbs :=
          Finset.add_sum_erase g.support (fun b ↦ (g b).natAbs) hb₀
        omega
      obtain ⟨steps', hsteps'⟩ := ih g' (hsupp'.trans hZ) hsum'
      refine ⟨Fin.cons (some (sg, ⟨b₀, hZ hb₀⟩)) steps', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      change g = unit + ∑ i : Fin m, signedStepTerm Z (steps' i)
      rw [← hsteps']
      exact (add_sub_cancel unit g).symm

/-- Explicit `Finset` of all signed words `full : Key →₀ ℤ` containing `a`, supported in `Z`,
with `ℓ¹` mass `≤ 4`, together with its quantitative cardinality bound `≤ 9 * (1 + 2 * Z.card) ^ 3`. -/
def visibleWordsContaining {Key : Type*} [DecidableEq Key] (a : Key) (Z : Finset Key) :
    Finset (Key →₀ ℤ) :=
  let decode : (Fin 9 × (Fin 3 → Option (Bool × ↥Z))) → (Key →₀ ℤ) :=
    fun p ↦ Finsupp.single a ((p.1.val : ℤ) - 4) + ∑ i : Fin 3, signedStepTerm Z (p.2 i)
  (Finset.univ.image decode).filter fun full ↦
    a ∈ full.support ∧ full.support ⊆ Z ∧ (∑ b ∈ full.support, |(full b : ℝ)|) ≤ 4

theorem mem_visibleWordsContaining {Key : Type*} [DecidableEq Key]
    {a : Key} {Z : Finset Key} {full : Key →₀ ℤ}
    (ha : a ∈ full.support) (hZ : full.support ⊆ Z)
    (hmass : (∑ b ∈ full.support, |(full b : ℝ)|) ≤ 4) :
    full ∈ visibleWordsContaining a Z := by
  unfold visibleWordsContaining
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, ha, hZ, hmass⟩
  have hsumNat : (∑ b ∈ full.support, (full b).natAbs) ≤ 4 := by
    have hcast : ((∑ b ∈ full.support, (full b).natAbs : ℕ) : ℝ) ≤ (4 : ℝ) := by
      push_cast
      refine (Finset.sum_congr rfl fun b _ ↦ (int_abs_cast_eq_natAbs (full b)).symm).trans_le hmass
    exact_mod_cast hcast
  have ha_ne : full a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have ha_pos : 1 ≤ (full a).natAbs := Int.natAbs_pos.mpr ha_ne
  have ha_le : (full a).natAbs ≤ 4 :=
    (Finset.single_le_sum (f := fun b ↦ (full b).natAbs) (fun _ _ ↦ Nat.zero_le _) ha).trans hsumNat
  have hshift_nonneg : 0 ≤ full a + 4 := by omega
  have hshift_lt : (full a + 4).toNat < 9 := by omega
  let c₀ : Fin 9 := ⟨(full a + 4).toNat, hshift_lt⟩
  have hc₀ : ((c₀.val : ℤ) - 4) = full a := by
    change ((full a + 4).toNat : ℤ) - 4 = full a
    omega
  let g : Key →₀ ℤ := full - Finsupp.single a (full a)
  have hg_a : g a = 0 := by simp [g]
  have hg_ne : ∀ b, b ≠ a → g b = full b := fun b hne ↦ by
    change full b - Finsupp.single a (full a) b = full b
    rw [Finsupp.single_eq_of_ne hne, sub_zero]
  have hg_supp : g.support ⊆ full.support.erase a := by
    intro b hb
    have hneq : b ≠ a := fun hEq ↦ (Finsupp.mem_support_iff.mp hb) (hEq ▸ hg_a)
    refine Finset.mem_erase.mpr ⟨hneq, Finsupp.mem_support_iff.mpr ?_⟩
    rw [← hg_ne b hneq]
    exact Finsupp.mem_support_iff.mp hb
  have hg_sum : (∑ b ∈ g.support, (g b).natAbs) ≤ 3 := by
    have h1 : ∑ b ∈ g.support, (g b).natAbs ≤ ∑ b ∈ full.support.erase a, (full b).natAbs := by
      calc
        ∑ b ∈ g.support, (g b).natAbs
            = ∑ b ∈ g.support, (full b).natAbs :=
              Finset.sum_congr rfl fun b hb ↦ by rw [hg_ne b (Finset.ne_of_mem_erase (hg_supp hb))]
        _ ≤ ∑ b ∈ full.support.erase a, (full b).natAbs :=
              Finset.sum_le_sum_of_subset hg_supp
    have h2 : (full a).natAbs + ∑ b ∈ full.support.erase a, (full b).natAbs =
        ∑ b ∈ full.support, (full b).natAbs :=
      Finset.add_sum_erase full.support (fun b ↦ (full b).natAbs) ha
    omega
  obtain ⟨steps, hsteps⟩ := exists_steps_of_sum_natAbs_le Z 3 g
    ((hg_supp.trans (Finset.erase_subset a _)).trans hZ) hg_sum
  refine ⟨(c₀, steps), Finset.mem_univ _, ?_⟩
  dsimp only
  rw [hc₀, ← hsteps]
  exact add_sub_cancel (Finsupp.single a (full a)) full

theorem card_visible_words_containing_le {Key : Type*} [DecidableEq Key]
    (a : Key) (Z : Finset Key) :
    (visibleWordsContaining a Z).card ≤ 9 * (1 + 2 * Z.card) ^ 3 := by
  unfold visibleWordsContaining
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  exact le_of_eq (by ring)

/-- **Sequential Max-Element Constant Spectral-Separation Draw** (pure parameter-stripped engine).
Orders `Key` arbitrarily and selects `ξ a ∈ Cov` one index at a time along the single non-degenerate
direction `v a` via `exists_good_slice_parameter_of_finite_words`, choosing each word's anchor to be
its maximum index so all earlier keys are already frozen. Zero multivariate Haar measure, zero
Fubini, and zero Lovász Local Lemma are needed! -/
theorem exists_sequential_constant_spectral_draw
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (hn : 0 < n)
    (pencil : Key → (Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ))
    (v : Key → Cov) (J_cross : Key → Key → (X →L[ℝ] X))
    (coeff : Key → ℝ) (zone : Key → Finset Key)
    {value δ₀ c_min τ : ℝ} {Z_max : ℕ}
    (hval : 0 < value) (hδ : 0 < δ₀) (hc : 0 < c_min) (hτ : 0 ≤ τ)
    (hv_norm : ∀ a, ‖v a‖ ≤ 1)
    (hv_det : ∀ a, δ₀ ≤ |(pencil a (v a)).det|)
    (hJ_diag : ∀ a, J_cross a a = ContinuousLinearMap.id ℝ X)
    (hcoeff : ∀ b, c_min ≤ |coeff b|)
    (hzone : ∀ a, (zone a).card ≤ Z_max)
    (hsmall : (9 * (1 + 2 * Z_max) ^ 3 : ℝ) *
      ((coefficientLengthConstant n value / δ₀) ^ ((n : ℝ)⁻¹) *
        (τ ^ ((n : ℝ)⁻¹) / c_min)) < 2 * value) :
    ∃ ξ : Key → Cov,
      (∀ a, ‖ξ a‖ ≤ value) ∧
      ∀ full : Key →₀ ℤ, 1 ≤ full.support.card →
        (∑ b ∈ full.support, |(full b : ℝ)|) ≤ 4 →
        (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
        ∃ a ∈ full.support,
          τ < |(pencil a (∑ b ∈ full.support,
            ((full b : ℝ) * coeff b) • ((ξ b).comp (J_cross a b)))).det| := by
  let M : ℕ := Fintype.card Key
  let e : Fin M ≃ Key := (Fintype.equivFin Key).symm
  have hind : ∀ k : ℕ, k ≤ M →
      ∃ ξ : Key → Cov,
        (∀ a, ‖ξ a‖ ≤ value) ∧
        ∀ full : Key →₀ ℤ, 1 ≤ full.support.card →
          (∑ b ∈ full.support, |(full b : ℝ)|) ≤ 4 →
          (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
          (∀ b ∈ full.support, (e.symm b).val < k) →
          ∃ a ∈ full.support,
            τ < |(pencil a (∑ b ∈ full.support,
              ((full b : ℝ) * coeff b) • ((ξ b).comp (J_cross a b)))).det| := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ ↦ by simpa only [norm_zero] using hval.le, ?_⟩
      intro full hcard _ _ hlt
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
      exact absurd (hlt b hb) (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      obtain ⟨ξ_prev, hnorm_prev, hsep_prev⟩ := ih (Nat.le_of_succ_le hk)
      let a₀ : Key := e ⟨k, hk⟩
      let W := visibleWordsContaining a₀ (zone a₀)
      let c_w : (Key →₀ ℤ) → ℝ := fun full ↦ (full a₀ : ℝ) * coeff a₀
      let η_w : (Key →₀ ℤ) → Cov := fun full ↦
        ∑ b ∈ full.support.erase a₀,
          ((full b : ℝ) * coeff b) • ((ξ_prev b).comp (J_cross a₀ b))
      have hW_card : (W.card : ℝ) ≤ (9 * (1 + 2 * Z_max) ^ 3 : ℝ) := by
        have h1 : W.card ≤ 9 * (1 + 2 * (zone a₀).card) ^ 3 :=
          card_visible_words_containing_le a₀ (zone a₀)
        have h2 : 9 * (1 + 2 * (zone a₀).card) ^ 3 ≤ 9 * (1 + 2 * Z_max) ^ 3 :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.add_le_add_left
            (Nat.mul_le_mul_left 2 (hzone a₀)) 1) 3)
        exact_mod_cast h1.trans h2
      have hsingle_nn : 0 ≤ (coefficientLengthConstant n value / δ₀) ^ ((n : ℝ)⁻¹) *
          (τ ^ ((n : ℝ)⁻¹) / c_min) := by
        have hK := coefficientLengthConstant_pos n hval.le
        positivity
      have hsmall_W : (W.card : ℝ) * ((coefficientLengthConstant n value / δ₀) ^ ((n : ℝ)⁻¹) *
          (τ ^ ((n : ℝ)⁻¹) / c_min)) < 2 * value :=
        (mul_le_mul_of_nonneg_right hW_card hsingle_nn).trans_lt hsmall
      have hc_w : ∀ full ∈ W, c_min ≤ |c_w full| := by
        intro full hfull
        have ha₀_mem : a₀ ∈ full.support := (Finset.mem_filter.mp hfull).2.1
        have ha₀_one : (1 : ℝ) ≤ |(full a₀ : ℝ)| := by
          have hne : full a₀ ≠ 0 := Finsupp.mem_support_iff.mp ha₀_mem
          have hnat : (1 : ℕ) ≤ (full a₀).natAbs := Int.natAbs_pos.mpr hne
          rw [int_abs_cast_eq_natAbs]
          exact_mod_cast hnat
        change c_min ≤ |(full a₀ : ℝ) * coeff a₀|
        rw [abs_mul]
        calc
          c_min = 1 * c_min := (one_mul c_min).symm
          _ ≤ |(full a₀ : ℝ)| * |coeff a₀| :=
            mul_le_mul ha₀_one (hcoeff a₀) hc.le (abs_nonneg _)
      obtain ⟨t, ht_in, ht_good⟩ := exists_good_slice_parameter_of_finite_words hn
        (pencil a₀) (v a₀) hval hδ hc hτ (hv_det a₀) W c_w η_w hc_w hsmall_W
      let ξ_new : Key → Cov := Function.update ξ_prev a₀ (t • v a₀)
      refine ⟨ξ_new, ?_, ?_⟩
      · intro a
        by_cases hEq : a = a₀
        · subst hEq
          simp only [ξ_new, Function.update_self, norm_smul, Real.norm_eq_abs]
          have ht_abs : |t| ≤ value := abs_le.mpr ht_in
          calc
            |t| * ‖v a₀‖ ≤ value * 1 := mul_le_mul ht_abs (hv_norm a₀) (norm_nonneg _) hval.le
            _ = value := mul_one value
        · simp only [ξ_new, Function.update_of_ne hEq]
          exact hnorm_prev a
      · intro full hcard hmass hvis hlt
        by_cases ha₀ : a₀ ∈ full.support
        · have hfull_W : full ∈ W :=
            mem_visibleWordsContaining ha₀ (fun b hb ↦ hvis a₀ ha₀ b hb) hmass
          refine ⟨a₀, ha₀, ?_⟩
          have hsum_eq :
              (∑ b ∈ full.support,
                ((full b : ℝ) * coeff b) • ((ξ_new b).comp (J_cross a₀ b))) =
              c_w full • (t • v a₀) + η_w full := by
            rw [← Finset.add_sum_erase _ _ ha₀]
            congr 1
            · simp only [ξ_new, Function.update_self, hJ_diag a₀, ContinuousLinearMap.comp_id, c_w]
            · refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hne : b ≠ a₀ := Finset.ne_of_mem_erase hb
              simp only [ξ_new, Function.update_of_ne hne]
          rw [hsum_eq]
          exact ht_good full hfull_W
        · have hlt_prev : ∀ b ∈ full.support, (e.symm b).val < k := by
            intro b hb
            have hne : b ≠ a₀ := fun hEq ↦ ha₀ (hEq ▸ hb)
            have hval_ne : (e.symm b).val ≠ k := by
              intro hEq
              apply hne
              have : e.symm b = ⟨k, hk⟩ := Fin.ext hEq
              exact (e.symm.injective (this.trans (e.symm_apply_apply ⟨k, hk⟩).symm))
            have hlt1 := hlt b hb
            omega
          obtain ⟨a, ha, hdet⟩ := hsep_prev full hcard hmass hvis hlt_prev
          refine ⟨a, ha, ?_⟩
          have hsum_eq :
              (∑ b ∈ full.support,
                ((full b : ℝ) * coeff b) • ((ξ_new b).comp (J_cross a b))) =
              ∑ b ∈ full.support,
                ((full b : ℝ) * coeff b) • ((ξ_prev b).comp (J_cross a b)) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hne : b ≠ a₀ := fun hEq ↦ ha₀ (hEq ▸ hb)
            simp only [ξ_new, Function.update_of_ne hne]
          rw [hsum_eq]
          exact hdet
  obtain ⟨ξ, hnorm, hsep⟩ := hind M le_rfl
  exact ⟨ξ, hnorm, fun full hcard hmass hvis ↦
    hsep full hcard hmass hvis (fun b _ ↦ (e.symm b).isLt)⟩

end AlgebraicAndSliceEngine

/-! ## Part A (Physical Wiring): `zone` Count, `pricedGridParameters` Gap, & Constant Spectral Draw -/

section PhysicalSpectralDraw

variable {n k stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ ⊕ ℕ)

omit [CompactSpace M] in
/-- Unconditional exponent gap for `pricedGridParameters`: whenever `2 * (n : ℝ) ≤ (cost.primaryCount.loss : ℝ)`
(which holds automatically for `samplingGridCountRate` via `samplingGridCountRate_spatial`, even
with an empty `Test` menu!), `par := pricedGridParameters ... rawRates cost` satisfies
`9 * (n : ℝ) ^ 2 * par.β < par.η`! -/
theorem pricedGridParameters_nine_sq_gap
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hloss : 2 * (n : ℝ) ≤ (cost.primaryCount.loss : ℝ)) :
    let par := pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀
      rawRates cost
    9 * (n : ℝ) ^ 2 * par.β < par.η := by
  intro par
  let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside stage m₀
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := L) (q := k) (M := M)
    tensor dual basis stage m₀ rates prices (nativeGridCountRate L n)
  let K := feedbackLossTotal Finset.univ inv
  have hK_nn : 0 ≤ K := feedbackLossTotal_nonneg Finset.univ inv
  have hK_ge : 4 * (n : ℝ) ≤ K := by
    have h0 : inv 0 ≤ K := feedbackLossTotal_term Finset.univ inv (Finset.mem_univ 0)
    have h0_eq : inv 0 = (2 : ℝ) * (cost.primaryCount.loss : ℝ) +
        (((prepaidGridBook (κ := Reg) («ι» := L) (q := k) (M := M) tensor dual basis m₀
          (nativeGridFeedbackDepth n stage) rates prices (nativeGridCountRate L n)).1 0).loss : ℝ) := by
      change (((0 : Fin 3).val + 2 : ℕ) : ℝ) * (prices.primaryCount.loss : ℝ) + _ = _
      have hpc : prices.primaryCount.loss = cost.primaryCount.loss := rfl
      rw [hpc]
      norm_num
    have hbook_nn : 0 ≤ (((prepaidGridBook (κ := Reg) («ι» := L) (q := k) (M := M) tensor dual basis m₀
          (nativeGridFeedbackDepth n stage) rates prices (nativeGridCountRate L n)).1 0).loss : ℝ) :=
      NNReal.coe_nonneg _
    linarith only [h0, h0_eq, hloss, hbook_nn]
  have hbal : par.η = feedbackSamplingDenominator n K * par.β :=
    physicalSamplingParameters_balance n stage K hK_nn
  have hden : 9 * (n : ℝ) ^ 2 < feedbackSamplingDenominator n K := by
    unfold feedbackSamplingDenominator
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hn_nn, hK_ge]
  rw [hbal]
  exact mul_lt_mul_of_pos_right hden par.beta_pos

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [Fintype L] [DecidableEq L]
  [CompactSpace M] [T2Space M] in
/-- Automatic coefficient bounds for any word `full` with `∑ |full b| ≤ 4` on `bandWidth` levels. -/
theorem band_coeff_bounds_of_word
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    {h : ℝ} (hp : 0 < h) (hsmall : h ≤ 1)
    {Key : Type*} (lvl : Key → Fin levels)
    (full : Key →₀ ℤ) (hmass : (∑ b ∈ full.support, |(full b : ℝ)|) ≤ 4) :
    let e := blockExponent stage
    let ref := h ^ (e + 2 * par.β)
    let width := fun b : Key ↦ bandWidth par levels h ((lvl b).val + 1)
    ∀ b ∈ full.support,
      let coeff := (full b : ℝ) * (ref / (width b) ^ 2)
      0 < ref ∧ ref ≤ (width b) ^ 2 ∧ h ^ (2 * par.β) ≤ |coeff| ∧ |coeff| ≤ 4 := by
  intro e ref width b hb coeff
  have href_pos : 0 < ref := Real.rpow_pos_of_pos hp _
  have hrange := band_range par positive hp hsmall ((lvl b).val + 1) (lvl b).isLt
  have htop := history_wave_ratio par positive hp hsmall (lvl b).isLt le_rfl
  have hfastest : ref = (bandWidth par levels h levels) ^ 2 := by
    rw [(band_endpoints (h := h) par positive).2, Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
  have href_le : ref ≤ (width b) ^ 2 :=
    hfastest.trans_le ((div_le_one htop.1).mp htop.2.2.2)
  have hwidth_sq_pos : 0 < (width b) ^ 2 := lt_of_lt_of_le href_pos href_le
  have hwidth_sq_le : (width b) ^ 2 ≤ h ^ e := by
    have hle := hrange.2.2.1
    have hsq := mul_self_le_mul_self hrange.1.le hle
    simpa only [sq, Real.mul_self_sqrt (Real.rpow_nonneg hp.le _)] using hsq
  have hratio_ge : h ^ (2 * par.β) ≤ ref / (width b) ^ 2 := by
    have h1 : ref / h ^ e ≤ ref / (width b) ^ 2 :=
      div_le_div_of_nonneg_left href_pos.le hwidth_sq_pos hwidth_sq_le
    have h2 : ref / h ^ e = h ^ (2 * par.β) := by
      dsimp only [ref]
      rw [Real.rpow_add hp, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp e).ne']
    exact h2.symm.trans_le h1
  have hratio_le : ref / (width b) ^ 2 ≤ 1 := (div_le_one hwidth_sq_pos).mpr href_le
  have hfull_ge : (1 : ℝ) ≤ |(full b : ℝ)| := by
    have hne : full b ≠ 0 := Finsupp.mem_support_iff.mp hb
    have hnat : (1 : ℕ) ≤ (full b).natAbs := Int.natAbs_pos.mpr hne
    rw [int_abs_cast_eq_natAbs]
    exact_mod_cast hnat
  have hfull_le : |(full b : ℝ)| ≤ 4 :=
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hb).trans hmass
  have habs_coeff : |coeff| = |(full b : ℝ)| * (ref / (width b) ^ 2) := by
    dsimp only [coeff]
    rw [abs_mul, abs_of_pos (div_pos href_pos hwidth_sq_pos)]
  refine ⟨href_pos, href_le, ?_, ?_⟩
  · rw [habs_coeff]
    calc
      h ^ (2 * par.β) = 1 * h ^ (2 * par.β) := (one_mul _).symm
      _ ≤ |(full b : ℝ)| * (ref / (width b) ^ 2) :=
        mul_le_mul hfull_ge hratio_ge (Real.rpow_nonneg hp.le _) (abs_nonneg _)
  · rw [habs_coeff]
    calc
      |(full b : ℝ)| * (ref / (width b) ^ 2) ≤ 4 * 1 :=
        mul_le_mul hfull_le hratio_le (div_nonneg href_pos.le hwidth_sq_pos.le) (by norm_num)
      _ = 4 := mul_one 4

/-- Explicit quantitative upper bound on `(historyVisibleZone ... a).card` in powers of
`h ^ (-3 * n * par.β)` via `HistoryLayerNeighbors.history_layer_neighbors`. -/
theorem historyVisibleZone_card_bound
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    (A : ℝ) (hA : 1 ≤ A) (overlap maxSheet maxSlot : ℕ) :
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    let C_zone : ℝ :=
      (levels : ℝ) * ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) * (4 * (A + 1) + 5) ^ n + 1
    0 < C_zone ∧
    ∃ limit : Pos,
      ∀ (base : MixedPhysicalSite Reg L n M), base.amplitude ≤ (limit : ℝ) →
        let h := base.amplitude
        let e := blockExponent stage
        let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
        let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
        let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
          mul_pos (d t).property (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
        ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ {Room : Type*} [Fintype Room]
          (owner : Room → L) (center : Room → X)
          (K : Room → Set X) (compact : ∀ r, IsCompact (K r))
          (sheets slots : Room → ℕ),
        (∀ r, sheets r ≤ maxSheet) → (∀ r, slots r ≤ maxSlot) →
        (∀ r, K r ⊆ closedBall (center r) (16 * (u : ℝ))) →
        (∀ r, closedBall (center r) (4 * (u : ℝ)) ⊆ (base.chart (owner r)).target) →
        (∀ x, (Finset.univ.filter (fun r ↦ x ∈ tsupport
          (materialPhysicalBump (base.chart (owner r)) (center r) u))).card ≤ overlap) →
        let Bank := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
        let Key := Σ t : Fin levels, Bank t
        let ownerOf := fun a : Key ↦ owner a.2.1
        let pointOf := fun a : Key ↦ physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
        ∀ (active : Key → Set X),
          let zone := historyVisibleZone base.chart ownerOf pointOf active halo
          ∀ a : Key, ((zone a).card : ℝ) ≤ C_zone * h ^ (-(3 * (n : ℝ) * par.β)) := by
  intro roomCap C_zone
  have hC_pos : 0 < C_zone := by
    have hA_pos : (0 : ℝ) ≤ 4 * (A + 1) + 5 := by linarith only [hA]
    dsimp only [C_zone]
    positivity
  obtain ⟨limCol, hcol⟩ := history_cluster_collar par (δ := 1) one_pos A hA
  refine ⟨hC_pos, limCol, ?_⟩
  intro base hamp h e halo d step u hu Room _ owner center K compact sheets slots
    hsh hsl hKsub hbuf4 hmany Bank Key ownerOf pointOf active zone a
  have hp : 0 < h := base.positive
  have hsmall : h ≤ 1 := base.small
  obtain ⟨_, hhalo_u, _, _⟩ := hcol h hp hamp
  have hhalo_le_u : halo ≤ (u : ℝ) := hhalo_u.trans_eq hu.symm
  have hhalo_nn : 0 ≤ halo := mul_nonneg (by linarith only [hA]) (Real.rpow_nonneg hp.le _)
  have hov := chart_overlap_of_material_bump_multiplicity base owner center u overlap hbuf4 hmany
  let originFn : Key → L → X := fun a₀ b ↦ base.chart b ((base.chart (ownerOf a₀)).symm (pointOf a₀))
  have hvis : ∀ a₀ b, b ∈ zone a₀ → dist (pointOf b) (originFn a₀ (owner b.2.1)) ≤ halo := by
    intro a₀ b hb
    exact (Finset.mem_filter.mp hb).2.2.2
  have hcard_nat := history_layer_neighbors owner center u overlap
    (fun b x ↦ by convert hov b x) K compact hKsub sheets slots maxSheet maxSlot hsh hsl
    step halo hhalo_nn hhalo_le_u originFn zone hvis a
  have hstep_lb : ∀ t : Fin levels, h ^ (e / 2 + 2 * par.β) ≤ (step t : ℝ) := by
    intro t
    have htop := history_wave_ratio par positive hp hsmall t.isLt le_rfl
    have hfastest : h ^ (e + 2 * par.β) = (bandWidth par levels h levels) ^ 2 := by
      rw [(band_endpoints (h := h) par positive).2, Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
    have hsq_ge : h ^ (e + 2 * par.β) ≤ (d t : ℝ) ^ 2 :=
      hfastest.trans_le ((div_le_one htop.1).mp htop.2.2.2)
    have hd_ge : h ^ (e / 2 + par.β) ≤ (d t : ℝ) := by
      have h1 : Real.sqrt (h ^ (e + 2 * par.β)) ≤ (d t : ℝ) := by
        calc
          Real.sqrt (h ^ (e + 2 * par.β)) ≤ Real.sqrt ((d t : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_ge
          _ = (d t : ℝ) := Real.sqrt_sq (d t).2.le
      refine (le_of_eq ?_).trans h1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
      congr 1
      ring
    calc
      h ^ (e / 2 + 2 * par.β) = h ^ (e / 2 + par.β) * h ^ par.β := by
        rw [← Real.rpow_add hp]
        congr 1
        ring
      _ ≤ (d t : ℝ) * h ^ par.β :=
        mul_le_mul_of_nonneg_right hd_ge (Real.rpow_nonneg hp.le _)
  have h1_le_pow : (1 : ℝ) ≤ h ^ (-(3 * par.β)) := by
    have hneg : -(3 * par.β) ≤ 0 := by linarith only [par.beta_pos]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp hsmall hneg
  have hratio_le : ∀ t : Fin levels,
      2 * (halo / (step t : ℝ)) + 5 ≤ (4 * (A + 1) + 5) * h ^ (-(3 * par.β)) := by
    intro t
    have hdiv : halo / (step t : ℝ) ≤ ((A + 1) * 2) * h ^ (-(3 * par.β)) := by
      calc
        halo / (step t : ℝ)
            ≤ halo / h ^ (e / 2 + 2 * par.β) :=
              div_le_div_of_nonneg_left hhalo_nn (Real.rpow_pos_of_pos hp _) (hstep_lb t)
        _ = ((A + 1) * 2) * (h ^ (e / 2 - par.β) / h ^ (e / 2 + 2 * par.β)) := by
              dsimp only [halo]; ring
        _ = ((A + 1) * 2) * h ^ (-(3 * par.β)) := by
              rw [← Real.rpow_sub hp]
              congr 2
              ring
    linarith only [hdiv, h1_le_pow]
  have hpow_le : ∀ t : Fin levels,
      (2 * (halo / (step t : ℝ)) + 5) ^ n ≤
        (4 * (A + 1) + 5) ^ n * h ^ (-(3 * (n : ℝ) * par.β)) := by
    intro t
    have hbase_nn : 0 ≤ 2 * (halo / (step t : ℝ)) + 5 :=
      add_nonneg (mul_nonneg (by norm_num) (div_nonneg hhalo_nn (step t).2.le)) (by norm_num)
    calc
      (2 * (halo / (step t : ℝ)) + 5) ^ n
          ≤ ((4 * (A + 1) + 5) * h ^ (-(3 * par.β))) ^ n :=
            pow_le_pow_left₀ hbase_nn (hratio_le t) n
      _ = (4 * (A + 1) + 5) ^ n * (h ^ (-(3 * par.β))) ^ n := mul_pow _ _ n
      _ = (4 * (A + 1) + 5) ^ n * h ^ (-(3 * (n : ℝ) * par.β)) := by
            rw [← Real.rpow_natCast (h ^ (-(3 * par.β))) n, ← Real.rpow_mul hp.le]
            congr 2
            ring
  have hsum_le :
      (∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
        (2 * (halo / (step t : ℝ)) + 5) ^ n) ≤
      (levels : ℝ) * ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) * (4 * (A + 1) + 5) ^ n *
        h ^ (-(3 * (n : ℝ) * par.β)) := by
    calc
      ∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
          (2 * (halo / (step t : ℝ)) + 5) ^ n
          ≤ ∑ _t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
            ((4 * (A + 1) + 5) ^ n * h ^ (-(3 * (n : ℝ) * par.β))) :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (hpow_le t) (Nat.cast_nonneg _)
      _ = (levels : ℝ) * ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
            (4 * (A + 1) + 5) ^ n * h ^ (-(3 * (n : ℝ) * par.β)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hceil_le : ((zone a).card : ℝ) ≤
      (∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
        (2 * (halo / (step t : ℝ)) + 5) ^ n) + 1 := by
    have h1 : ((zone a).card : ℝ) ≤
        (⌈∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
          (2 * (halo / (step t : ℝ)) + 5) ^ n⌉₊ : ℝ) := by exact_mod_cast hcard_nat
    have hsum_nn : 0 ≤ ∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
        (2 * (halo / (step t : ℝ)) + 5) ^ n :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg hhalo_nn (step t).2.le))
          (by norm_num)) n)
    exact h1.trans (Nat.ceil_lt_add_one hsum_nn).le
  have h1_le_pown : (1 : ℝ) ≤ h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hneg : -(3 * (n : ℝ) * par.β) ≤ 0 := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hn_nn, par.beta_pos]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp hsmall hneg
  calc
    ((zone a).card : ℝ)
        ≤ (levels : ℝ) * ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) * (4 * (A + 1) + 5) ^ n *
            h ^ (-(3 * (n : ℝ) * par.β)) + 1 := hceil_le.trans (add_le_add hsum_le le_rfl)
    _ ≤ (levels : ℝ) * ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) * (4 * (A + 1) + 5) ^ n *
            h ^ (-(3 * (n : ℝ) * par.β)) + 1 * h ^ (-(3 * (n : ℝ) * par.β)) := by
          linarith only [h1_le_pown]
    _ = C_zone * h ^ (-(3 * (n : ℝ) * par.β)) := by
          dsimp only [C_zone]
          ring

omit [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M] in
/-- Pre-`par` transport of room-center pencil non-degeneracy to every lattice point `pt ∈ closedBall c (4 * u)`
via Round 4's `pencil_det_drift_from_room_center`. -/
theorem exists_point_pencil_nondegeneracy_of_room_center
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    {row inverse δ₀ : ℝ} (hrn : 0 ≤ row) (hinv : 0 ≤ inverse) (hδ : 0 < δ₀) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ limit : Pos,
      ∀ {h : ℝ}, 0 < h → h ≤ (limit : ℝ) →
      ∀ u : Pos,
        (u : ℝ) = 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
        (N : NormalMeanChart S k F e σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
        {order : ℕ} (domain : Set X) (c pt : X),
        PurchasedNormalRowBounds N metric order domain (128 * (u : ℝ)) row inverse →
        closedBall c (8 * (u : ℝ)) ⊆ domain → domain ⊆ N.domain →
        pt ∈ closedBall c (4 * (u : ℝ)) →
        ∀ (oldCenter : (N.row c).ker ≃ₗᵢ[ℝ] X) (oldPt : (N.row pt).ker ≃ₗᵢ[ℝ] X) (v : Cov),
          ‖v‖ ≤ 1 →
          δ₀ ≤ |(materialGridCenterMatrix tensor dual basis (N.row c) oldCenter v).det| →
          δ₁ ≤ |(materialGridCenterMatrix tensor dual basis (N.row pt) oldPt v).det| := by
  obtain ⟨price, hprice1, hdrift⟩ :=
    pencil_det_drift_from_room_center (k := k) (M := M) tensor dual basis 1
  let δ₁ : ℝ := δ₀ / (2 * price)
  have hδ₁_pos : 0 < δ₁ := div_pos hδ (by linarith only [hprice1])
  let target : ℝ := min 1 δ₁
  have htarget_pos : 0 < target := lt_min one_pos hδ₁_pos
  let coeff : ℝ := inverse * row * (33 / 32)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  have hexp_pos : 0 < blockExponent stage / 2 - blockExponent stage / 640 := by
    have he := blockExponent_pos stage
    linarith only [he]
  let lim_r : ℝ := fixedSourceThreshold coeff (blockExponent stage / 2 - blockExponent stage / 640) target
  obtain ⟨hlim_pos, _, hlim_spec⟩ := fixedSourceThreshold_spec hcoeff_nn hexp_pos htarget_pos
  refine ⟨δ₁, hδ₁_pos, ⟨lim_r, hlim_pos⟩, ?_⟩
  intro h hp hle u hu F e σ N metric order domain c pt hrows hsub hdom hpt oldCenter oldPt v hv hdet
  have hprod_le : inverse * (row * (4 * (u : ℝ))) ≤ target := by
    have heq : inverse * (row * (4 * (u : ℝ))) =
        h ^ (blockExponent stage / 2 - blockExponent stage / 640) * coeff := by
      rw [hu]; dsimp only [coeff]; ring
    rw [heq]
    simpa only [one_mul, pow_one] using
      hlim_spec h 1 hp hle one_pos le_rfl 1 le_rfl coeff hcoeff_nn le_rfl
  have hstep := hdrift N metric domain c pt u hrn hinv hrows hsub hdom hpt
    (hprod_le.trans (min_le_left _ _)) oldCenter oldPt v hv
  have hdrift_le : inverse * (row * (4 * (u : ℝ))) ≤ δ₁ := hprod_le.trans (min_le_right _ _)
  have hprice_mul : price * δ₁ = δ₀ / 2 := by
    dsimp only [δ₁]
    have hp0 : price ≠ 0 := (zero_lt_one.trans_le hprice1).ne'
    field_simp [hp0]
  have h1 : δ₀ / 2 ≤ price * |(materialGridCenterMatrix tensor dual basis (N.row pt) oldPt v).det| := by
    have hmul := mul_le_mul_of_nonneg_left hdrift_le (zero_le_one.trans hprice1)
    nlinarith only [hdet, hstep, hmul, hprice_mul]
  have hp0 : 0 < 2 * price := by linarith only [hprice1]
  exact (div_le_iff₀ hp0).mpr (by linarith only [h1])

/-- **Flagship Part A Theorem**: Unconditional room-constant spectral-separation draw (`fee = 0`)
at any reached physical site, discharging Obligation #3 from room-center pencil non-degeneracy
alone (handles BOTH `n = 0` and `1 ≤ n`!). -/
theorem exists_room_constant_spectral_draw_at_reached_site
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    {A value δ₀ row inverse : ℝ}
    (hA : 1 ≤ A) (hval : 0 < value) (hδ : 0 < δ₀) (hrn : 0 ≤ row) (hinv : 0 ≤ inverse)
    (overlap maxSheet maxSlot : ℕ)
    (hgap : 9 * (n : ℝ) ^ 2 * par.β < par.η) :
    ∃ limit : Pos,
      ∀ (base : MixedPhysicalSite Reg L n M), base.amplitude ≤ (limit : ℝ) →
        let h := base.amplitude
        let e := blockExponent stage
        let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
        let ref := h ^ (e + 2 * par.β)
        let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
        let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
          mul_pos (d t).property (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
        ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
        ∀ {Room : Type*} [Fintype Room]
          (owner : Room → L) (center : Room → X)
          (K : Room → Set X) (compact : ∀ r, IsCompact (K r))
          (sheets slots : Room → ℕ),
        (∀ r, sheets r ≤ maxSheet) → (∀ r, slots r ≤ maxSlot) →
        (∀ r, K r ⊆ closedBall (center r) (16 * (u : ℝ))) →
        (∀ r, closedBall (center r) (8 * (u : ℝ)) ⊆
          (base.chart (owner r)).target ∩ (base.chart (owner r)).symm ⁻¹' base.window (owner r)) →
        (∀ x, (Finset.univ.filter (fun r ↦ x ∈ tsupport
          (materialPhysicalBump (base.chart (owner r)) (center r) u))).card ≤ overlap) →
        let Bank := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
        let Key := Σ t : Fin levels, Bank t
        let ownerOf := fun a : Key ↦ owner a.2.1
        let centerOf := fun a : Key ↦ center a.2.1
        let pointOf := fun a : Key ↦ physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
        let chartOf := fun a : Key ↦ base.chart (ownerOf a)
        let widthOf := fun a : Key ↦ bandWidth par levels h (a.1.val + 1)
        ∀ (active : Key → Set X)
          (N : ∀ r : Room, NormalMeanChart S k base.reference (base.chart (owner r)) base.σ)
          (metric : S ≃L[ℝ] StrongDual ℝ S)
          (domain : Room → Set X)
          (oldCenter : ∀ r : Room, ((N r).row (center r)).ker ≃ₗᵢ[ℝ] X)
          (oldPt : ∀ a : Key, ((N a.2.1).row (pointOf a)).ker ≃ₗᵢ[ℝ] X),
        (∀ a, pointOf a ∈ closedBall (centerOf a) (4 * (u : ℝ))) →
        (∀ r, PurchasedNormalRowBounds (N r) metric 0 (domain r) (128 * (u : ℝ)) row inverse ∧
          closedBall (center r) (8 * (u : ℝ)) ⊆ domain r ∧ domain r ⊆ (N r).domain) →
        (∀ r, ∃ v : Cov, ‖v‖ ≤ 1 ∧
          δ₀ ≤ |(materialGridCenterMatrix tensor dual basis ((N r).row (center r)) (oldCenter r) v).det|) →
        let zone := historyVisibleZone base.chart ownerOf pointOf active halo
        let pencil := fun a ξ ↦
          materialGridCenterMatrix tensor dual basis ((N a.2.1).row (pointOf a)) (oldPt a) ξ
        ∃ draw : Key → X → Cov,
          (∀ a q₀, DifferentiableAt ℝ (draw a) q₀ ∧ ‖draw a q₀‖ ≤ value ∧
            ‖fderiv ℝ (draw a) q₀‖ ≤ (0 : ℝ) / (u : ℝ)) ∧
          ∀ full : Key →₀ ℤ, 2 ≤ full.support.card →
            (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun b : Key ↦ (full b : ℝ) * (ref / (widthOf b) ^ 2)
              let frozen := fun b : Key ↦
                let cross := ((chartOf b) : M → X) ∘ ((chartOf a).symm : X → M)
                (draw b (cross (pointOf a))).comp (fderiv ℝ cross (pointOf a))
              (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (widthOf b) ^ 2 ∧
                h ^ (2 * par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
              h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen b)).det| := by
  by_cases hn0 : n = 0
  · refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
    intro base hamp h e halo ref d step u hu Room _ owner center K compact sheets slots
      _ _ _ _ _ Bank Key ownerOf centerOf pointOf chartOf widthOf active N metric domain
      oldCenter oldPt _ _ _ zone pencil
    refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
    · intro a q₀
      exact ⟨differentiableAt_const (0 : Cov), by simpa only [norm_zero] using hval.le,
        norm_fderiv_const_le_zero_div⟩
    · intro full hcard hmass _
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < full.support.card)
      refine ⟨a, ha, band_coeff_bounds_of_word par positive base.positive base.small
        (fun b : Key ↦ b.1) full hmass, ?_⟩
      have hdet1 : ∀ ξ : Cov, |(pencil a ξ).det| = 1 := fun _ ↦ by
        subst hn0
        rw [Matrix.det_isEmpty, abs_one]
      rw [hdet1]
      have hdetLoss_pos : 0 < par.detLoss := by
        unfold PhysicalFeedbackParameters.detLoss
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith only [par.eta_pos, par.beta_pos, hn_nn]
      exact Real.rpow_lt_one base.positive.le (hamp.trans_lt (by norm_num)) hdetLoss_pos
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨hC_pos, limZone, hzoneAt⟩ :=
      historyVisibleZone_card_bound (L := L) (M := M) par positive A hA overlap maxSheet maxSlot
    set C_zone : ℝ :=
      (levels : ℝ) *
        (((Fintype.card L * (history_room_net n).choose.card * overlap) * maxSheet * maxSlot : ℕ) : ℝ) *
        (4 * (A + 1) + 5) ^ n + 1
    obtain ⟨δ₁, hδ₁_pos, limNondeg, hnondeg⟩ :=
      exists_point_pencil_nondegeneracy_of_room_center (k := k) (stage := stage) (M := M)
        tensor dual basis hrn hinv hδ
    let C_words : ℝ := 9 * (3 * (C_zone + 1)) ^ 3
    let C_slice : ℝ := (coefficientLengthConstant n value / δ₁) ^ ((n : ℝ)⁻¹)
    let C_tot : ℝ := C_words * C_slice
    have hC_tot_nn : 0 ≤ C_tot := by
      have hK := coefficientLengthConstant_pos n hval.le
      positivity
    have hmargin_pos : 0 < par.η / (n : ℝ) - 9 * (n : ℝ) * par.β := by
      rw [sub_pos, lt_div_iff₀ hn_pos]
      nlinarith only [hgap]
    let limPow : ℝ := fixedSourceThreshold C_tot (par.η / (n : ℝ) - 9 * (n : ℝ) * par.β) value
    obtain ⟨hlimPow_pos, _, hlimPow_spec⟩ :=
      fixedSourceThreshold_spec hC_tot_nn hmargin_pos (show 0 < value by exact hval)
    refine ⟨⟨min (min (limZone : ℝ) (limNondeg : ℝ)) limPow,
      lt_min (lt_min limZone.2 limNondeg.2) hlimPow_pos⟩, ?_⟩
    intro base hamp h e halo ref d step u hu Room _ owner center K compact sheets slots
      hsh hsl hKsub hbuf8 hmany Bank Key ownerOf centerOf pointOf chartOf widthOf active
      N metric domain oldCenter oldPt hpt4 hN hcenterNondeg zone pencil
    have hampZ : base.amplitude ≤ (limZone : ℝ) :=
      hamp.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hampN : h ≤ (limNondeg : ℝ) :=
      hamp.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hampP : h ≤ limPow := hamp.trans (min_le_right _ _)
    have hp : 0 < h := base.positive
    have hbuf4 : ∀ r : Room, closedBall (center r) (4 * (u : ℝ)) ⊆ (base.chart (owner r)).target :=
      fun r ↦ (closedBall_subset_closedBall
        (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))).trans ((hbuf8 r).trans inter_subset_left)
    have hzoneCard := hzoneAt base hampZ u hu owner center K compact sheets slots hsh hsl
      hKsub hbuf4 hmany active
    choose v_room hv_norm hv_det using hcenterNondeg
    let Z_max : ℕ := ⌊C_zone * h ^ (-(3 * (n : ℝ) * par.β))⌋₊
    have hZ_max_bound : ∀ a : Key, (zone a).card ≤ Z_max := fun a ↦
      Nat.le_floor (hzoneCard a)
    have h1_le_pown : (1 : ℝ) ≤ h ^ (-(3 * (n : ℝ) * par.β)) := by
      have hneg : -(3 * (n : ℝ) * par.β) ≤ 0 := by nlinarith only [hn_pos, par.beta_pos]
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp base.small hneg
    have hZ_real : (1 + 2 * (Z_max : ℝ)) ≤ (3 * (C_zone + 1)) * h ^ (-(3 * (n : ℝ) * par.β)) := by
      have hfl : (Z_max : ℝ) ≤ C_zone * h ^ (-(3 * (n : ℝ) * par.β)) :=
        Nat.floor_le (mul_nonneg hC_pos.le (Real.rpow_nonneg hp.le _))
      nlinarith only [hfl, h1_le_pown, hC_pos]
    have hcomb_le : (9 * (1 + 2 * (Z_max : ℝ)) ^ 3 : ℝ) ≤
        C_words * h ^ (-(9 * (n : ℝ) * par.β)) := by
      have hcube : (1 + 2 * (Z_max : ℝ)) ^ 3 ≤
          ((3 * (C_zone + 1)) * h ^ (-(3 * (n : ℝ) * par.β))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hZ_real 3
      calc
        9 * (1 + 2 * (Z_max : ℝ)) ^ 3
            ≤ 9 * ((3 * (C_zone + 1)) * h ^ (-(3 * (n : ℝ) * par.β))) ^ 3 :=
              mul_le_mul_of_nonneg_left hcube (by norm_num)
        _ = C_words * (h ^ (-(3 * (n : ℝ) * par.β))) ^ 3 := by
              rw [mul_pow]; dsimp only [C_words]; ring
        _ = C_words * h ^ (-(9 * (n : ℝ) * par.β)) := by
              rw [← Real.rpow_natCast (h ^ (-(3 * (n : ℝ) * par.β))) 3, ← Real.rpow_mul hp.le]
              congr 2; push_cast; ring
    have htau_ratio : (h ^ par.detLoss) ^ ((n : ℝ)⁻¹) / h ^ (2 * par.β) = h ^ (par.η / (n : ℝ)) := by
      rw [← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
      congr 1
      unfold PhysicalFeedbackParameters.detLoss
      field_simp [hn_pos.ne']
      ring
    have hsmall_seq : (9 * (1 + 2 * Z_max) ^ 3 : ℝ) *
        (C_slice * ((h ^ par.detLoss) ^ ((n : ℝ)⁻¹) / h ^ (2 * par.β))) < 2 * value := by
      have hC_slice_nn : 0 ≤ C_slice := by
        have hK := coefficientLengthConstant_pos n hval.le
        positivity
      have hprod_le : (9 * (1 + 2 * (Z_max : ℝ)) ^ 3) *
          (C_slice * h ^ (par.η / (n : ℝ))) ≤
          h ^ (par.η / (n : ℝ) - 9 * (n : ℝ) * par.β) * C_tot := by
        calc
          (9 * (1 + 2 * (Z_max : ℝ)) ^ 3) * (C_slice * h ^ (par.η / (n : ℝ)))
              ≤ (C_words * h ^ (-(9 * (n : ℝ) * par.β))) * (C_slice * h ^ (par.η / (n : ℝ))) :=
                mul_le_mul_of_nonneg_right hcomb_le (mul_nonneg hC_slice_nn (Real.rpow_nonneg hp.le _))
          _ = (h ^ (-(9 * (n : ℝ) * par.β)) * h ^ (par.η / (n : ℝ))) * C_tot := by
                dsimp only [C_tot]; ring
          _ = h ^ (par.η / (n : ℝ) - 9 * (n : ℝ) * par.β) * C_tot := by
                rw [← Real.rpow_add hp]
                congr 2; ring
      have hbound_val : h ^ (par.η / (n : ℝ) - 9 * (n : ℝ) * par.β) * C_tot ≤ value := by
        simpa only [one_mul, pow_one] using
          hlimPow_spec h 1 hp hampP one_pos le_rfl 1 le_rfl C_tot hC_tot_nn le_rfl
      rw [htau_ratio]
      calc
        (9 * (1 + 2 * (Z_max : ℝ)) ^ 3) * (C_slice * h ^ (par.η / (n : ℝ)))
            ≤ value := hprod_le.trans hbound_val
        _ < 2 * value := by linarith only [hval]
    let linPencil : Key → (Cov →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := fun a ↦
      materialGridCenterMatrix_linear tensor dual basis ((N a.2.1).row (pointOf a)) (oldPt a)
    let J_cross : Key → Key → (X →L[ℝ] X) := fun a b ↦
      fderiv ℝ (((chartOf b) : M → X) ∘ ((chartOf a).symm : X → M)) (pointOf a)
    have hJ_diag : ∀ a : Key, J_cross a a = ContinuousLinearMap.id ℝ X := by
      intro a
      have hptT : pointOf a ∈ (chartOf a).target := hbuf4 a.2.1 (hpt4 a)
      have hev : (((chartOf a) : M → X) ∘ ((chartOf a).symm : X → M)) =ᶠ[𝓝 (pointOf a)] id := by
        filter_upwards [(chartOf a).open_target.mem_nhds hptT] with y hy
        exact (chartOf a).right_inv hy
      dsimp only [J_cross]
      rw [hev.fderiv_eq, fderiv_id]
    have hpt_det : ∀ a : Key, δ₁ ≤ |(linPencil a (v_room a.2.1)).det| := fun a ↦
      hnondeg hp hampN u hu (N a.2.1) metric (domain a.2.1) (centerOf a) (pointOf a)
        (hN a.2.1).1 (hN a.2.1).2.1 (hN a.2.1).2.2 (hpt4 a) (oldCenter a.2.1) (oldPt a)
        (v_room a.2.1) (hv_norm a.2.1) (hv_det a.2.1)
    have hratio_ge : ∀ b : Key, h ^ (2 * par.β) ≤ |ref / (widthOf b) ^ 2| := by
      intro b
      have hrange := band_range par positive hp base.small (b.1.val + 1) b.1.isLt
      have htop := history_wave_ratio par positive hp base.small b.1.isLt le_rfl
      have hfastest : ref = (bandWidth par levels h levels) ^ 2 := by
        rw [(band_endpoints (h := h) par positive).2, Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
      have href_le : ref ≤ (widthOf b) ^ 2 :=
        hfastest.trans_le ((div_le_one htop.1).mp htop.2.2.2)
      have href_pos : 0 < ref := Real.rpow_pos_of_pos hp _
      have hw_pos : 0 < (widthOf b) ^ 2 := lt_of_lt_of_le href_pos href_le
      have hw_le : (widthOf b) ^ 2 ≤ h ^ e := by
        have hsq := mul_self_le_mul_self hrange.1.le hrange.2.2.1
        simpa only [sq, Real.mul_self_sqrt (Real.rpow_nonneg hp.le _)] using hsq
      rw [abs_of_pos (div_pos href_pos hw_pos)]
      have h1 : ref / h ^ e ≤ ref / (widthOf b) ^ 2 :=
        div_le_div_of_nonneg_left href_pos.le hw_pos hw_le
      have h2 : ref / h ^ e = h ^ (2 * par.β) := by
        dsimp only [ref]
        rw [Real.rpow_add hp, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp e).ne']
      exact h2.symm.trans_le h1
    obtain ⟨ξ, hξ_norm, hξ_sep⟩ := exists_sequential_constant_spectral_draw hn linPencil
      (fun a ↦ v_room a.2.1) J_cross (fun b ↦ ref / (widthOf b) ^ 2) zone
      hval hδ₁_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_nonneg hp.le _)
      (fun a ↦ hv_norm a.2.1) hpt_det hJ_diag hratio_ge hZ_max_bound
      (by simpa only [C_slice] using hsmall_seq)
    refine ⟨fun a _ ↦ ξ a, ?_, ?_⟩
    · intro a q₀
      exact ⟨differentiableAt_const (ξ a), hξ_norm a, norm_fderiv_const_le_zero_div⟩
    · intro full hcard hmass hvis
      obtain ⟨a, ha, hdet⟩ := hξ_sep full (by omega) hmass hvis
      refine ⟨a, ha, band_coeff_bounds_of_word par positive hp base.small (fun b : Key ↦ b.1)
        full hmass, hdet⟩

end PhysicalSpectralDraw

/-! ## Part B: Per-Room `NormalMeanChart` & `PurchasedNormalRowBounds` from Reached-Site Geometry -/

section PerRoomNormalChart

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

variable {n k stage : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Compactness of the set of bounded linear maps `S →L[ℝ] E k` admitting a right inverse of
operator norm `≤ K_inv`. Every element is automatically surjective. -/
theorem isCompact_boundedRightInverse_rows (R_max K_inv : ℝ) :
    let K_set : Set (S →L[ℝ] CriticalEmbedding.E k) :=
      {R | ‖R‖ ≤ R_max ∧ ∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T R ∧ ‖T‖ ≤ K_inv}
    IsCompact K_set ∧ ∀ R ∈ K_set, Function.Surjective R := by
  intro K_set
  refine ⟨?_, fun R hR ↦ by obtain ⟨T, hT, _⟩ := hR.2; exact hT.surjective⟩
  have hsub : K_set ⊆ closedBall (0 : S →L[ℝ] CriticalEmbedding.E k) R_max := fun R hR ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hR.1
  have hclosed : IsClosed K_set := by
    let P : Set ((S →L[ℝ] CriticalEmbedding.E k) × (CriticalEmbedding.E k →L[ℝ] S)) :=
      {p | ‖p.1‖ ≤ R_max ∧ ‖p.2‖ ≤ K_inv ∧ p.1.comp p.2 = ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)}
    have hP_closed : IsClosed P := by
      have hc1 : IsClosed {p : (S →L[ℝ] CriticalEmbedding.E k) × (CriticalEmbedding.E k →L[ℝ] S) |
          ‖p.1‖ ≤ R_max} := isClosed_le (continuous_norm.comp continuous_fst) continuous_const
      have hc2 : IsClosed {p : (S →L[ℝ] CriticalEmbedding.E k) × (CriticalEmbedding.E k →L[ℝ] S) |
          ‖p.2‖ ≤ K_inv} := isClosed_le (continuous_norm.comp continuous_snd) continuous_const
      have hc3 : IsClosed {p : (S →L[ℝ] CriticalEmbedding.E k) × (CriticalEmbedding.E k →L[ℝ] S) |
          p.1.comp p.2 = ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)} :=
        isClosed_eq ((ContinuousLinearMap.compL ℝ (CriticalEmbedding.E k) S
          (CriticalEmbedding.E k)).continuous₂) continuous_const
      exact hc1.inter (hc2.inter hc3)
    have hP_sub : P ⊆ closedBall (0 : S →L[ℝ] CriticalEmbedding.E k) R_max ×ˢ
        closedBall (0 : CriticalEmbedding.E k →L[ℝ] S) K_inv := fun p hp ↦
      ⟨by simpa only [mem_closedBall, dist_zero_right] using hp.1,
       by simpa only [mem_closedBall, dist_zero_right] using hp.2.1⟩
    have hP_compact : IsCompact P :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hP_closed hP_sub
    have hEq : K_set = Prod.fst '' P := by
      ext R
      constructor
      · rintro ⟨hR, T, hT, hTn⟩
        refine ⟨(R, T), ⟨hR, hTn, ?_⟩, rfl⟩
        exact ContinuousLinearMap.ext fun w ↦ hT w
      · rintro ⟨⟨R', T⟩, ⟨hR, hTn, hcomp⟩, rfl⟩
        exact ⟨hR, T, fun w ↦ congrArg (fun f : CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k ↦ f w) hcomp, hTn⟩
    rw [hEq]
    exact (hP_compact.image continuous_fst).isClosed
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

/-- Self-contained perturbation bound for `FullMetricRowJetPrice` around any compact set of
bounded-right-inverse rows, directly from `metricRowRightInverse_smooth` (zero heavy imports!). -/
theorem exists_compact_fullMetricRowJetPrice_ball
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    (order : ℕ) (R_max K_inv : ℝ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ inverseCost : ℝ, 0 ≤ inverseCost ∧
      ∀ (C : S →L[ℝ] CriticalEmbedding.E k),
        ‖C‖ ≤ R_max →
        (∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T C ∧ ‖T‖ ≤ K_inv) →
        ∀ (F : S →L[ℝ] CriticalEmbedding.E k), ‖F - C‖ ≤ δ₁ →
          FullMetricRowJetPrice met (order + 513) inverseCost F := by
  let K_set : Set (S →L[ℝ] CriticalEmbedding.E k) :=
    {R | ‖R‖ ≤ R_max ∧ ∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T R ∧ ‖T‖ ≤ K_inv}
  obtain ⟨hK_comp, hK_onto⟩ := isCompact_boundedRightInverse_rows (S := S) (k := k) R_max K_inv
  let U_surj : Set (S →L[ℝ] CriticalEmbedding.E k) := {F | Function.Surjective F}
  have hU_open : IsOpen U_surj := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have hK_sub : K_set ⊆ U_surj := fun C hC ↦ hK_onto C hC
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  let K_pad : Set (S →L[ℝ] CriticalEmbedding.E k) := cthickening δ₁ K_set
  have hK_pad_sub : K_pad ⊆ U_surj :=
    (cthickening_subset_thickening' hδ₀_pos (by dsimp only [δ₁]; linarith only [hδ₀_pos] : δ₁ < δ₀) K_set).trans hthick
  have hK_pad_comp : IsCompact K_pad := hK_comp.cthickening
  let g : (S →L[ℝ] CriticalEmbedding.E k) → (CriticalEmbedding.E k →L[ℝ] S) :=
    metricRowRightInverse met
  have hg_smooth : ContDiffOn ℝ ∞ g U_surj := fun F hF ↦
    (CriticalEmbedding.SignedPencils.P04.metricRowRightInverse_smooth met hpos F hF).contDiffWithinAt
  have hcont : ∀ j ≤ order + 513, ContinuousOn (fun F ↦ ‖iteratedFDeriv ℝ j g F‖) K_pad := by
    intro j _
    have hsm : ContDiffOn ℝ j g U_surj := hg_smooth.of_le (by simp)
    have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ j g U_surj) U_surj :=
      hsm.continuousOn_iteratedFDerivWithin le_rfl hU_open.uniqueDiffOn
    have heq : EqOn (iteratedFDeriv ℝ j g) (iteratedFDerivWithin ℝ j g U_surj) U_surj :=
      fun F hF ↦ (iteratedFDerivWithin_of_isOpen j hU_open hF).symm
    exact ((hcont_within.congr heq).mono hK_pad_sub).norm
  have hbdd_j : ∀ j : Fin (order + 514), ∃ B : ℝ, 0 ≤ B ∧ ∀ F ∈ K_pad, ‖iteratedFDeriv ℝ j.val g F‖ ≤ B := by
    intro j
    by_cases hne : K_pad.Nonempty
    · obtain ⟨F₀, _, hmax⟩ := hK_pad_comp.exists_isMaxOn hne (hcont j.val (Nat.lt_succ_iff.mp j.isLt))
      exact ⟨‖iteratedFDeriv ℝ j.val g F₀‖, norm_nonneg _, fun F hF ↦ hmax hF⟩
    · exact ⟨0, le_rfl, fun F hF ↦ (hne ⟨F, hF⟩).elim⟩
  choose B_j hB_nn hB_le using hbdd_j
  let inverseCost : ℝ := ∑ j : Fin (order + 514), B_j j
  have hinv_nn : 0 ≤ inverseCost := Finset.sum_nonneg fun j _ ↦ hB_nn j
  refine ⟨δ₁, hδ₁_pos, inverseCost, hinv_nn, ?_⟩
  intro C hCR hCT F hFC
  have hC_mem : C ∈ K_set := ⟨hCR, hCT⟩
  have hF_pad : F ∈ K_pad := by
    have hdist : dist F C ≤ δ₁ := by rwa [dist_eq_norm]
    exact Metric.mem_cthickening_of_dist_le F C δ₁ K_set hC_mem hdist
  have hF_onto : Function.Surjective F := hK_pad_sub hF_pad
  have hderiv : ∀ j ≤ order + 513, ‖iteratedFDeriv ℝ j g F‖ ≤ inverseCost := by
    intro j hj
    let jFin : Fin (order + 514) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hB_le jFin F hF_pad).trans (Finset.single_le_sum (fun i _ ↦ hB_nn i) (Finset.mem_univ jFin))
  refine ⟨hF_onto, metricRowRightInverse_rightInverse met hpos F hF_onto, ?_, hderiv⟩
  simpa only [norm_iteratedFDeriv_zero] using hderiv 0 (Nat.zero_le _)

private theorem firstJetNormal_const_smul {p : ℕ} (A : X →L[ℝ] CriticalEmbedding.E p)
    {s : ℝ} (hs : s ≠ 0) :
    firstJetNormal (s • A) = firstJetNormal A := by
  unfold firstJetNormal
  congr 1
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨s • x, by rw [map_smul]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨s⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]⟩

private theorem starProjection_eq_of_eq {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {K₁ K₂ : Submodule ℝ E'} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

private theorem firstJetNormal_starProjection_const_smul {p : ℕ}
    (A : X →L[ℝ] CriticalEmbedding.E p) {s : ℝ} (hs : s ≠ 0) :
    (firstJetNormal (s • A)).starProjection = (firstJetNormal A).starProjection :=
  starProjection_eq_of_eq (firstJetNormal_const_smul A hs)

private theorem physicalMaterialShapeRow_const_smul
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (μ s : ℝ) (hs : s ≠ 0)
    (G : X → Y) (frame : X → CriticalEmbedding.E k →L[ℝ] Y)
    {Ω : Set X} (op : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    EqOn (physicalMaterialShapeRow tensor (s * μ) (s • G) frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)))
      (physicalMaterialShapeRow tensor μ G frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))) Ω := by
  intro z hz
  have hsG : ContDiffOn ℝ ∞ (s • G) Ω := contDiffOn_const.smul hG
  have hEq : PhysicalRowReading tensor (s * μ) (s • G) frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
      (physicalMaterialShapeRow tensor μ G frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))) z := by
    intro a b
    have hread := physicalMaterialShapeRow_read tensor μ G frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) (hG.contDiffAt (op.mem_nhds hz)) a b
    refine hread.trans ?_
    have hf1 : fderiv ℝ (s • G) z = s • fderiv ℝ G z :=
      ((hG.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul s |>.fderiv
    have hf2 : fderiv ℝ (fderiv ℝ (s • G)) z = s • fderiv ℝ (fderiv ℝ G) z := by
      have hev : fderiv ℝ (s • G) =ᶠ[𝓝 z] fun y ↦ s • fderiv ℝ G y := by
        filter_upwards [op.mem_nhds hz] with y hy
        exact ((hG.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul s |>.fderiv
      rw [hev.fderiv_eq]
      exact (((hG.fderiv_of_isOpen op (m := ∞) (by simp)).contDiffAt
        (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul s |>.fderiv
    change μ⁻¹ • ((frame z).comp (ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))).adjoint
        ((firstJetNormal (fderiv ℝ G z)).starProjection (fderiv ℝ (fderiv ℝ G) z a b)) =
      (s * μ)⁻¹ • ((frame z).comp (ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))).adjoint
        ((firstJetNormal (fderiv ℝ (s • G) z)).starProjection (fderiv ℝ (fderiv ℝ (s • G)) z a b))
    have hcoeff : (s * μ)⁻¹ * s = μ⁻¹ := by
      rw [mul_inv, mul_comm s⁻¹ μ⁻¹, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    rw [hf1, hf2, firstJetNormal_starProjection_const_smul _ hs, smul_apply, smul_apply,
      map_smul, map_smul, smul_smul, hcoeff]
  exact (hEq.eq_material (hsG.contDiffAt (op.mem_nhds hz))).symm

omit [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M] in
/-- Explicit construction of a room-level `NormalMeanChart S k F e σ` on `ball c tRad` from a
frozen normal frame `U : E k →L[ℝ] Y` and smoothness/injectivity/surjectivity of the room shape row. -/
def frozenRoomNormalMeanChart
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (c : X) {tRad : ℝ} (ht : 0 < tRad)
    (hinside : ball c tRad ⊆ e.target)
    (U : CriticalEmbedding.E k →L[ℝ] Y)
    (hFc : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) (ball c tRad))
    (hinj : ∀ z ∈ ball c tRad, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) z))
    (honto : ∀ z ∈ ball c tRad,
      Function.Surjective (physicalMaterialShapeRow tensor σ (F ∘ (e.symm : X → M))
        (fun y ↦ (firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y)).starProjection.comp U)
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) z)) :
    NormalMeanChart S k F e σ :=
  let Fc := F ∘ (e.symm : X → M)
  let frame := fun y ↦ (firstJetNormal (fderiv ℝ Fc y)).starProjection.comp U
  let id₀ := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
  let sP : ContDiffOn ℝ ∞ (fun y ↦ (firstJetNormal (fderiv ℝ Fc y)).starProjection) (ball c tRad) :=
    smooth_normed_frame_normal_projection (fderiv ℝ Fc)
      (hFc.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)) hinj
  let sFrame : ContDiffOn ℝ ∞ frame (ball c tRad) := sP.clm_comp contDiffOn_const
  { domain := ball c tRad
    openDomain := isOpen_ball
    inside := hinside
    support := closedBall c (tRad / 2)
    compact := isCompact_closedBall c (tRad / 2)
    buffered := closedBall_subset_ball (by linarith only [ht])
    stress := tensor
    metric := fun _ ↦ met
    row := physicalMaterialShapeRow tensor σ Fc frame id₀
    frame := frame
    forcing := fun _ ↦ 0
    metricSmooth := contDiffOn_const
    rowSmooth := by
      apply physicalMaterialShapeRow_smooth
      intro i
      apply contDiffOn_infty.mpr
      intro j
      have hcol : ContDiffOn ℝ ∞ (physicalShapeColumns frame id₀ i) (ball c tRad) :=
        sFrame.clm_apply contDiffOn_const
      exact NewBatch09.contDiffOn_normalizedNormalShapeRow σ Fc _ isOpen_ball j
        (hFc.of_le (by simp)) (hcol.of_le (by simp))
        (fun z _ ↦ (firstJetNormal (fderiv ℝ Fc z)).starProjection_apply_mem _)
    frameSmooth := sFrame
    forcingSmooth := contDiffOn_const
    positive := fun _ _ q hq ↦ hpos q hq
    onto := honto
    vanishes := fun _ _ _ ↦ rfl
    normal := fun z _ b ↦ (firstJetNormal (fderiv ℝ Fc z)).starProjection_apply_mem (U b)
    shape := fun z hz v w ↦ by
      have hread := physicalMaterialShapeRow_read tensor σ Fc frame id₀
        (hFc.contDiffAt (isOpen_ball.mem_nhds hz)) v w
      simpa only [id₀, ContinuousLinearMap.comp_id, nativeSecondFormArray, firstJetNormal,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply] using hread }

omit [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M] in
private theorem frozen_normal_chart_of_local_map
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    (order : ℕ)
    {μ lam rowCost δ₁ inverseCost K_scaled G_scaled C_proj : ℝ}
    (hlam_pos : 0 < lam) (hrowCost_nn : 0 ≤ rowCost)
    (hG_scaled_nn : 0 ≤ G_scaled) (hC_proj_pos : 0 < C_proj)
    (hG_C : G_scaled * C_proj ≤ 1)
    (hpert : ∀ (C : S →L[ℝ] CriticalEmbedding.E k), ‖C‖ ≤ rowCost →
      (∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T C ∧ ‖T‖ ≤ K_scaled) →
      ∀ (F' : S →L[ℝ] CriticalEmbedding.E k), ‖F' - C‖ ≤ δ₁ →
        FullMetricRowJetPrice met (order + 513) inverseCost F')
    (F : M → Y) (e : OpenPartialHomeomorph M X) (scale : Pos)
    (c : X) (tRad : ℝ) (htRad_pos : 0 < tRad)
    (hinside : ball c tRad ⊆ e.target)
    (U : CriticalEmbedding.E k →L[ℝ] Y) (W : Pos)
    (hW1 : (W : ℝ) ≤ 1) (h2t_W2 : 2 * tRad ≤ (W : ℝ) ^ 2)
    (hdrift_le : rowCost * tRad ≤ δ₁) :
    let localG := ((scale : ℝ)⁻¹ • F) ∘ (e.symm : X → M)
    let U₀ : CriticalEmbedding.E k →L[ℝ] Y := lam • U
    let refRaw := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp U
    let refScaled := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp U₀
    let rawRow := physicalMaterialShapeRow tensor μ localG refRaw
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
    let rowScaled := physicalMaterialShapeRow tensor μ localG refScaled
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
    ContDiffOn ℝ ∞ localG (ball c tRad) →
    (∀ z ∈ ball c tRad, Function.Injective (fderiv ℝ localG z)) →
    ‖U₀‖ ≤ G_scaled →
    (∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T (rawRow c) ∧ lam⁻¹ * ‖T‖ ≤ K_scaled) →
    WeightedJetBound 1 ⟨1, one_pos⟩ (ball c tRad) rowScaled rowCost →
    WeightedJetBound (order + 1) W (ball c tRad) rowScaled rowCost →
    NativeAccelerationJets.JetBudget (order + 1) W (ball c tRad) (ball c tRad)
      (fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection) C_proj →
    ∃ N : NormalMeanChart S k F e ((scale : ℝ) * μ),
      N.stress = tensor ∧
      N.domain = ball c tRad ∧
      N.metric = (fun _ ↦ met) ∧
      (N.row c).ker = (rawRow c).ker ∧
      PurchasedNormalRowBounds N met order (ball c tRad) tRad rowCost inverseCost := by
  intro localG U₀ refRaw refScaled rawRow rowScaled hsmoothG hinjG hU₀_norm hcenterInv
    hrow1_jet hrowH_jet hproj_jet
  have hrow_scale : ∀ z ∈ ball c tRad, rowScaled z = lam • rawRow z := by
    intro z hz
    have hsm := hsmoothG.contDiffAt (isOpen_ball.mem_nhds hz)
    have hread : PhysicalRowReading tensor μ localG refScaled
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) (fun y ↦ lam • rawRow y) z := by
      intro a b
      have hraw := physicalMaterialShapeRow_read tensor μ localG refRaw
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) hsm a b
      change lam • rawRow z (tensor.symm (symmetricSquareProduct X a b)) = _
      rw [hraw]
      have hadj : ((refScaled z).comp (ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))).adjoint =
          lam • ((refRaw z).comp (ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))).adjoint := by
        have hcomp : refScaled z = lam • refRaw z := by
          apply ContinuousLinearMap.ext
          intro v
          change (firstJetNormal (fderiv ℝ localG z)).starProjection (lam • U v) =
            lam • (firstJetNormal (fderiv ℝ localG z)).starProjection (U v)
          exact map_smul _ lam (U v)
        simp only [ContinuousLinearMap.comp_id, hcomp, map_smul]
      rw [hadj, smul_apply, smul_comm]
    exact (hread.eq_material hsm).symm
  have hrowScaled_c_norm : ‖rowScaled c‖ ≤ rowCost := by
    have h0 := hrow1_jet.2 0 (Nat.zero_le 1) c (mem_ball_self htRad_pos)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
  have hrowScaled_c_inv : ∃ T : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse T (rowScaled c) ∧ ‖T‖ ≤ K_scaled := by
    obtain ⟨T, hT, hTn⟩ := hcenterInv
    refine ⟨lam⁻¹ • T, ?_, ?_⟩
    · intro w
      rw [hrow_scale c (mem_ball_self htRad_pos), smul_apply, smul_apply, map_smul,
        smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, hT w]
    · rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
  have hrowScaled_smooth : ContDiffOn ℝ ∞ rowScaled (ball c tRad) := by
    apply physicalMaterialShapeRow_smooth
    intro i
    apply contDiffOn_infty.mpr
    intro j
    have sP := smooth_normed_frame_normal_projection (fderiv ℝ localG)
      (hsmoothG.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)) hinjG
    have hcol : ContDiffOn ℝ ∞ (physicalShapeColumns refScaled
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) i) (ball c tRad) :=
      (sP.clm_comp contDiffOn_const).clm_apply contDiffOn_const
    exact NewBatch09.contDiffOn_normalizedNormalShapeRow μ localG _ isOpen_ball j
      (hsmoothG.of_le (by simp)) (hcol.of_le (by simp))
      (fun z _ ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection_apply_mem _)
  have hrowScaled_fderiv : ∀ z ∈ ball c tRad, ‖fderiv ℝ rowScaled z‖ ≤ rowCost := by
    intro z hz
    have h1 := hrow1_jet.2 1 le_rfl z hz
    rwa [pow_one, one_mul, norm_iteratedFDeriv_one] at h1
  have hrowScaled_full : ∀ z ∈ ball c tRad, FullMetricRowJetPrice met (order + 513) inverseCost (rowScaled z) := by
    intro z hz
    have hmvt : ‖rowScaled z - rowScaled c‖ ≤ rowCost * ‖z - c‖ :=
      (convex_ball c tRad).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hrowScaled_smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
        hrowScaled_fderiv (mem_ball_self htRad_pos) hz
    have hzc : ‖z - c‖ ≤ tRad := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hz).le
    have hdiff : ‖rowScaled z - rowScaled c‖ ≤ δ₁ :=
      hmvt.trans ((mul_le_mul_of_nonneg_left hzc hrowCost_nn).trans hdrift_le)
    exact hpert (rowScaled c) hrowScaled_c_norm hrowScaled_c_inv (rowScaled z) hdiff
  have href_eq : F ∘ (e.symm : X → M) = (scale : ℝ) • localG := by
    funext z
    change F (e.symm z) = (scale : ℝ) • ((scale : ℝ)⁻¹ • F (e.symm z))
    rw [smul_inv_smul₀ scale.property.ne']
  have hFc_smooth : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) (ball c tRad) := by
    rw [href_eq]
    exact contDiffOn_const.smul hsmoothG
  have hFc_inj : ∀ z ∈ ball c tRad, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) z) := by
    intro z hz
    have hf1 : fderiv ℝ (F ∘ (e.symm : X → M)) z = (scale : ℝ) • fderiv ℝ localG z := by
      rw [href_eq]
      exact ((hsmoothG.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
        (scale : ℝ) |>.fderiv
    rw [hf1]
    intro v₁ v₂ hv
    exact hinjG z hz (smul_right_injective Y scale.property.ne' hv)
  have hframe_eq : EqOn
      (fun y ↦ (firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y)).starProjection.comp U₀)
      refScaled (ball c tRad) := by
    intro y hy
    have hf1 : fderiv ℝ (F ∘ (e.symm : X → M)) y = (scale : ℝ) • fderiv ℝ localG y := by
      rw [href_eq]
      exact ((hsmoothG.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul
        (scale : ℝ) |>.fderiv
    dsimp only [refScaled]
    rw [hf1, firstJetNormal_starProjection_const_smul _ scale.property.ne']
  have hrow_eq : EqOn
      (physicalMaterialShapeRow tensor ((scale : ℝ) * μ) (F ∘ (e.symm : X → M))
        (fun y ↦ (firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y)).starProjection.comp U₀)
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)))
      rowScaled (ball c tRad) := by
    intro z hz
    have hsm_Fc := hFc_smooth.contDiffAt (isOpen_ball.mem_nhds hz)
    have hsame_frame :
        physicalMaterialShapeRow tensor ((scale : ℝ) * μ) (F ∘ (e.symm : X → M))
          (fun y ↦ (firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y)).starProjection.comp U₀)
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) z =
        physicalMaterialShapeRow tensor ((scale : ℝ) * μ) (F ∘ (e.symm : X → M))
          refScaled (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) z := by
      have hread : PhysicalRowReading tensor ((scale : ℝ) * μ) (F ∘ (e.symm : X → M))
          (fun y ↦ (firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y)).starProjection.comp U₀)
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
          (physicalMaterialShapeRow tensor ((scale : ℝ) * μ) (F ∘ (e.symm : X → M))
            refScaled (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))) z := by
        intro a b
        have h0 := physicalMaterialShapeRow_read tensor ((scale : ℝ) * μ)
          (F ∘ (e.symm : X → M)) refScaled
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) hsm_Fc a b
        rw [h0, hframe_eq hz]
      exact (hread.eq_material hsm_Fc).symm
    rw [hsame_frame, href_eq]
    exact physicalMaterialShapeRow_const_smul tensor μ (scale : ℝ) scale.property.ne' localG
      refScaled isOpen_ball hsmoothG hz
  let N : NormalMeanChart S k F e ((scale : ℝ) * μ) :=
    frozenRoomNormalMeanChart tensor met hpos c htRad_pos hinside U₀ hFc_smooth hFc_inj
      (fun z hz ↦ by rw [hrow_eq hz]; exact (hrowScaled_full z hz).1)
  have hN_row_eq : EqOn N.row rowScaled (ball c tRad) := hrow_eq
  have hN_frame_eq : EqOn N.frame refScaled (ball c tRad) := hframe_eq
  have hfd_eq : EqOn (fderiv ℝ N.row) (fderiv ℝ rowScaled) (ball c tRad) := fun y hy ↦
    (hN_row_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq
  have h2t_le_W : 2 * tRad ≤ (W : ℝ) := by
    have hWsq_le : (W : ℝ) ^ 2 ≤ (W : ℝ) := by nlinarith only [W.2, hW1]
    exact h2t_W2.trans hWsq_le
  have hpurchased : PurchasedNormalRowBounds N met order (ball c tRad) tRad rowCost inverseCost := by
    refine ⟨fun z hz ↦ by rw [hN_row_eq hz]; exact hrowScaled_full z hz, ?_⟩
    intro v hv Z hZ
    have hv_le_W : (v : ℝ) ≤ (W : ℝ) := hv.trans h2t_le_W
    have hv_le_W2 : (v : ℝ) ≤ (W : ℝ) ^ 2 := hv.trans h2t_W2
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hrowCost_nn, fun j hj z hz ↦ ?_⟩
      rw [((hN_row_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hZ hz))).iteratedFDeriv ℝ j).eq_of_nhds]
      calc
        (v : ℝ) ^ j * ‖iteratedFDeriv ℝ j rowScaled z‖
            ≤ (W : ℝ) ^ j * ‖iteratedFDeriv ℝ j rowScaled z‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le hv_le_W j) (norm_nonneg _)
        _ ≤ rowCost := hrowH_jet.2 j (hj.trans (Nat.le_succ order)) z (hZ hz)
    · refine ⟨hrowCost_nn, fun j hj z hz ↦ ?_⟩
      rw [((hfd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hZ hz))).iteratedFDeriv ℝ j).eq_of_nhds,
        norm_iteratedFDeriv_fderiv]
      cases j with
      | zero =>
        rw [pow_zero, one_mul, norm_iteratedFDeriv_one]
        exact hrowScaled_fderiv z (hZ hz)
      | succ j' =>
        have hv_pow : (v : ℝ) ^ (j' + 1) ≤ (W : ℝ) ^ (j' + 2) := by
          calc
            (v : ℝ) ^ (j' + 1) = (v : ℝ) * (v : ℝ) ^ j' := by ring
            _ ≤ (W : ℝ) ^ 2 * (W : ℝ) ^ j' :=
              mul_le_mul hv_le_W2 (pow_le_pow_left₀ v.2.le hv_le_W j')
                (pow_nonneg v.2.le j') (sq_nonneg _)
            _ = (W : ℝ) ^ (j' + 2) := by ring
        calc
          (v : ℝ) ^ (j' + 1) * ‖iteratedFDeriv ℝ (j' + 2) rowScaled z‖
              ≤ (W : ℝ) ^ (j' + 2) * ‖iteratedFDeriv ℝ (j' + 2) rowScaled z‖ :=
                mul_le_mul_of_nonneg_right hv_pow (norm_nonneg _)
          _ ≤ rowCost := hrowH_jet.2 (j' + 2) (by omega) z (hZ hz)
    · refine ⟨by norm_num, fun j hj z hz ↦ ?_⟩
      rw [((hN_frame_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hZ hz))).iteratedFDeriv ℝ j).eq_of_nhds]
      let post := (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E k) Y Y).flip U₀
      have hpost_norm : ‖post‖ ≤ G_scaled :=
        post.opNorm_le_bound hG_scaled_nn fun A ↦
          (A.opNorm_comp_le U₀).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hU₀_norm (norm_nonneg _))
      have hcomp_eq : refScaled = post ∘ (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) := rfl
      have hsm_P := (smooth_normed_frame_normal_projection (fderiv ℝ localG)
        (hsmoothG.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)) hinjG).contDiffAt
        (isOpen_ball.mem_nhds (hZ hz))
      rw [hcomp_eq, post.iteratedFDeriv_comp_left hsm_P (by simp)]
      have hnorm_le : ‖post.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) z)‖ ≤
          G_scaled * ‖iteratedFDeriv ℝ j (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) z‖ :=
        (post.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right hpost_norm (norm_nonneg _))
      calc
        (v : ℝ) ^ j * ‖post.compContinuousMultilinearMap _‖
            ≤ (v : ℝ) ^ j * (G_scaled * ‖iteratedFDeriv ℝ j
                (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) z‖) :=
              mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg v.2.le j)
        _ ≤ (W : ℝ) ^ j * (G_scaled * ‖iteratedFDeriv ℝ j
                (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) z‖) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le hv_le_W j)
                (mul_nonneg hG_scaled_nn (norm_nonneg _))
        _ = G_scaled * ((W : ℝ) ^ j * ‖iteratedFDeriv ℝ j
                (fun y ↦ (firstJetNormal (fderiv ℝ localG y)).starProjection) z‖) := by ring
        _ ≤ G_scaled * C_proj :=
              mul_le_mul_of_nonneg_left (hproj_jet.2.2 j (hj.trans (Nat.le_succ order)) z (hZ hz))
                hG_scaled_nn
        _ ≤ 1 := hG_C
        _ ≤ 2 := by norm_num
  have hker_eq : (N.row c).ker = (rawRow c).ker := by
    ext q
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hN_row_eq (mem_ball_self htRad_pos), hrow_scale c (mem_ball_self htRad_pos),
      smul_apply, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hlam_pos.ne', fun h ↦ Or.inr h⟩
  exact ⟨N, rfl, rfl, rfl, hker_eq, hpurchased⟩

omit [DecidableEq L] [CompactSpace M] [T2Space M] in
/-- **Flagship Part B Theorem**: Pre-`par`, pre-state construction of per-room `NormalMeanChart`
and `PurchasedNormalRowBounds` on `ball c tRad` (both at `min tRad (1/2)` and `128 * u`), directly
from reached-site `PhysicalCorrectionOrderAt` + `PhysicalIterationStandard`, a frozen normal frame `U`
whose room-center shape row has bounded right inverse `≤ K_inv`, and a curvature scale `W`
(`2 * tRad ≤ W ^ 2`). Notice `(rowCost, inverseCost, limit)` are chosen **strictly before `par`**! -/
theorem exists_frozen_room_normal_chart_and_purchased_rows
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    (order : ℕ)
    {α L_map μ G_frame H_curv K_inv : ℝ}
    (ap : 0 < α) (mp : 0 < μ)
    (hG_nn : 0 ≤ G_frame) (hH_nn : 0 ≤ H_curv) (_hK_nn : 0 ≤ K_inv) :
    ∃ rowCost : ℝ, 0 ≤ rowCost ∧
    ∃ inverseCost : ℝ, 0 ≤ inverseCost ∧
    ∃ limit : Pos,
      ∀ (par : PhysicalFeedbackParameters n stage)
        (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
        (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock)
        (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
        (ρ : ℝ) (unit : μ ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
        {Q : ℕ},
        order + 1 ≤ Q →
        PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
        PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
          μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
        let h := base.amplitude
        let e := blockExponent stage
        let tRad := 33 * h ^ (e / 2 - e / 640)
        ∀ u : Pos, (u : ℝ) = tRad / 128 →
        ∀ (o : L) (c : X),
          ball c tRad ⊆ base.obs o →
        let localG := base.G ∘ ((base.chart o).symm : X → M)
        ∀ (U : CriticalEmbedding.E k →L[ℝ] Y), ‖U‖ ≤ G_frame →
        let refRaw := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp U
        let rawRow := physicalMaterialShapeRow tensor μ localG refRaw
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
        (∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T (rawRow c) ∧ ‖T‖ ≤ K_inv) →
        ∀ (W : Pos), (W : ℝ) ≤ 1 → (W : ℝ) ≤ p.width * h ^ (blocks stage).ε →
          2 * tRad ≤ (W : ℝ) ^ 2 →
          (∀ j ≤ order + 1, ∀ z ∈ ball c tRad,
            (W : ℝ) ^ j * (|μ⁻¹| * ‖iteratedFDeriv ℝ (j + 2) localG z‖) ≤ H_curv) →
          ∃ N : NormalMeanChart S k base.reference (base.chart o) base.σ,
            N.stress = tensor ∧
            N.domain = ball c tRad ∧
            N.metric = (fun _ ↦ met) ∧
            (N.row c).ker = (rawRow c).ker ∧
            PurchasedNormalRowBounds N met order (ball c tRad) (min tRad (1 / 2))
              rowCost inverseCost ∧
            PurchasedNormalRowBounds N met order (ball c (128 * (u : ℝ))) (128 * (u : ℝ))
              rowCost inverseCost ∧
            closedBall c (8 * (u : ℝ)) ⊆ ball c (128 * (u : ℝ)) := by
  let P_map : ℝ := max L_map 1
  have hP_nn : 0 ≤ P_map := zero_le_one.trans (le_max_right _ _)
  let H_eff : ℝ := max H_curv (|μ⁻¹| * P_map)
  have hH_eff_nn : 0 ≤ H_eff := hH_nn.trans (le_max_left _ _)
  obtain ⟨C_proj, hC_proj_pos, hproj_all⟩ :=
    exists_weighted_frozen_projection_price n (criticalDim n) (order + 1) α P_map ap hP_nn
  obtain ⟨C_row1, hC_row1_pos, hrow1_all⟩ :=
    exists_frozen_material_row_budget (p₁ := criticalDim n) (q₁ := k) tensor 1 α P_map ap hP_nn
  obtain ⟨C_rowH, hC_rowH_pos, hrowH_all⟩ :=
    exists_frozen_material_row_budget (p₁ := criticalDim n) (q₁ := k) tensor (order + 1) α P_map ap hP_nn
  let lam : ℝ := (max 1 (C_proj * max G_frame 1))⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hlam_G : lam * G_frame ≤ (C_proj)⁻¹ := by
    have h1 : C_proj * G_frame ≤ max 1 (C_proj * max G_frame 1) :=
      (mul_le_mul_of_nonneg_left (le_max_left G_frame 1) hC_proj_pos.le).trans (le_max_right _ _)
    have hden_pos : 0 < max 1 (C_proj * max G_frame 1) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [show lam * G_frame = G_frame / max 1 (C_proj * max G_frame 1) by dsimp only [lam]; ring]
    rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hC_proj_pos]
    linarith only [h1]
  let G_scaled : ℝ := lam * G_frame
  have hG_scaled_nn : 0 ≤ G_scaled := mul_nonneg hlam_pos.le hG_nn
  let R1 : ℝ := ∑ i : Fin k, ‖materialRowInsertion tensor i‖ * (2 ^ 1 * (G_scaled * C_row1) * H_eff)
  let RH : ℝ := ∑ i : Fin k, ‖materialRowInsertion tensor i‖ *
    (2 ^ (order + 1) * (G_scaled * C_rowH) * H_eff)
  let rowCost : ℝ := max R1 RH
  have hR1_nn : 0 ≤ R1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hRH_nn : 0 ≤ RH := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrowCost_nn : 0 ≤ rowCost := hR1_nn.trans (le_max_left _ _)
  let K_scaled : ℝ := max 1 (C_proj * max G_frame 1) * K_inv
  obtain ⟨δ₁, hδ₁_pos, inverseCost, hinv_nn, hpert⟩ :=
    exists_compact_fullMetricRowJetPrice_ball (k := k) met hpos order rowCost K_scaled
  let limRad : Pos := (material_radius_entry stage).choose
  let driftCoeff : ℝ := 33 * (rowCost + 1)
  have hdrift_nn : 0 ≤ driftCoeff := by positivity
  have hexp_pos : 0 < blockExponent stage / 2 - blockExponent stage / 640 := by
    have he := blockExponent_pos stage; linarith only [he]
  let limDrift : ℝ := fixedSourceThreshold driftCoeff (blockExponent stage / 2 - blockExponent stage / 640) δ₁
  obtain ⟨hlimDrift_pos, _, hlimDrift_spec⟩ :=
    fixedSourceThreshold_spec hdrift_nn hexp_pos hδ₁_pos
  refine ⟨rowCost, hrowCost_nn, inverseCost, hinv_nn,
    ⟨min (limRad : ℝ) limDrift, lt_min limRad.2 hlimDrift_pos⟩, ?_⟩
  intro par atlas win centers scale hs blocks g Fstar sm ρ unit p phase0 tune0 Q hQ
    hcorr hstd heps hamp base h e tRad u hu o c hball_obs localG U hU refRaw rawRow
    hcenterInv W hW1 hWw h2t_W2 hcurvW
  have hampR : h ≤ (limRad : ℝ) := hamp.trans (min_le_left _ _)
  have hampD : h ≤ limDrift := hamp.trans (min_le_right _ _)
  have hp : 0 < h := base.positive
  have htRad_pos : 0 < tRad := mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)
  have hinside : ball c tRad ⊆ (base.chart o).target := fun z hz ↦
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff o) _ _ (hball_obs hz)
  have hmapW := hcorr.carrier_map_prices hs ap o (ball c tRad) (ball c tRad) Subset.rfl hball_obs
    (W : ℝ) W.2.le hWw
  have hsmoothG : ContDiffOn ℝ ∞ localG (ball c tRad) := hmapW.1
  have hinjG : ∀ z ∈ ball c tRad, Function.Injective (fderiv ℝ localG z) := hmapW.2.1
  have hcoercG : ∀ z ∈ ball c tRad, ∀ v : X, α * ‖v‖ ≤ ‖fderiv ℝ localG z v‖ := by
    intro z hz v
    have hsq' : (α * ‖v‖) ^ 2 ≤ ‖fderiv ℝ localG z v‖ ^ 2 := by
      rw [mul_pow]
      exact hmapW.2.2.1 z hz v
    by_contra hlt
    push Not at hlt
    have h1 : ‖fderiv ℝ localG z v‖ ^ 2 < (α * ‖v‖) ^ 2 := by
      nlinarith [norm_nonneg (fderiv ℝ localG z v)]
    linarith only [h1, hsq']
  have hlow_fderiv1 : WeightedJetBound 1 ⟨1, one_pos⟩ (ball c tRad) (fderiv ℝ localG) P_map := by
    refine ⟨hP_nn, fun j hj z hz ↦ ?_⟩
    rw [one_pow, one_mul, norm_iteratedFDeriv_fderiv]
    exact ((hcorr.global_comparison_jets hs o z (hball_obs hz)).2.1 (j + 1) (by omega) (by omega)).trans
      (le_max_left _ _)
  have hlow_curv1 : ∀ j ≤ 1, ∀ z ∈ ball c tRad,
      ((⟨1, one_pos⟩ : Pos) : ℝ) ^ j * (|μ⁻¹| * ‖iteratedFDeriv ℝ (j + 2) localG z‖) ≤ H_eff := by
    intro j hj z hz
    rw [one_pow, one_mul]
    have hle : ‖iteratedFDeriv ℝ (j + 2) localG z‖ ≤ L_map :=
      (hcorr.global_comparison_jets hs o z (hball_obs hz)).2.1 (j + 2) (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (abs_nonneg _)).trans
      (le_max_right _ _)
  have hW_fderiv : WeightedJetBound (order + 1) W (ball c tRad) (fderiv ℝ localG) P_map := by
    refine ⟨hP_nn, fun j hj z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hmapW.2.2.2 j (hj.trans hQ) z hz
  let U₀ : CriticalEmbedding.E k →L[ℝ] Y := lam • U
  have hU₀_norm : ‖U₀‖ ≤ G_scaled := by
    dsimp only [U₀, G_scaled]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    exact mul_le_mul_of_nonneg_left hU hlam_pos.le
  let refScaled := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp U₀
  let rowScaled := physicalMaterialShapeRow tensor μ localG refScaled
    (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
  have hrow1_jet : WeightedJetBound 1 ⟨1, one_pos⟩ (ball c tRad) rowScaled rowCost :=
    let h := (hrow1_all ⟨1, one_pos⟩ (ball c tRad) (ball c tRad) isOpen_ball Subset.rfl localG
      hsmoothG hinjG hcoercG hlow_fderiv1 μ H_eff hH_eff_nn hlow_curv1 U₀ G_scaled hU₀_norm).2
    ⟨hrowCost_nn, fun j hj z hz ↦ (h.2 j hj z hz).trans (le_max_left R1 RH)⟩
  have hrowH_jet : WeightedJetBound (order + 1) W (ball c tRad) rowScaled rowCost :=
    let h := (hrowH_all W (ball c tRad) (ball c tRad) isOpen_ball Subset.rfl localG
      hsmoothG hinjG hcoercG hW_fderiv μ H_eff hH_eff_nn
      (fun j hj z hz ↦ (hcurvW j hj z hz).trans (le_max_left _ _)) U₀ G_scaled hU₀_norm).2
    ⟨hrowCost_nn, fun j hj z hz ↦ (h.2 j hj z hz).trans (le_max_right R1 RH)⟩
  have hproj_jet := hproj_all W (ball c tRad) (ball c tRad) isOpen_ball Subset.rfl localG
    hsmoothG hinjG hcoercG hW_fderiv
  have hG_C : G_scaled * C_proj ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_right hlam_G hC_proj_pos.le
    rwa [inv_mul_cancel₀ hC_proj_pos.ne'] at hle
  have hcenterInv' : ∃ T : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse T (rawRow c) ∧ lam⁻¹ * ‖T‖ ≤ K_scaled := by
    obtain ⟨T, hT, hTn⟩ := hcenterInv
    refine ⟨T, hT, ?_⟩
    have hinv_lam : lam⁻¹ = max 1 (C_proj * max G_frame 1) := inv_inv _
    rw [hinv_lam]
    exact mul_le_mul_of_nonneg_left hTn (le_trans zero_le_one (le_max_left _ _))
  have hdrift_le : rowCost * tRad ≤ δ₁ := by
    have h1 : rowCost * tRad ≤ h ^ (blockExponent stage / 2 - blockExponent stage / 640) * driftCoeff := by
      dsimp only [tRad, driftCoeff]
      have hrp := Real.rpow_nonneg hp.le (blockExponent stage / 2 - blockExponent stage / 640)
      nlinarith only [hrp, hrowCost_nn]
    exact h1.trans (by
      simpa only [one_mul, pow_one] using
        hlimDrift_spec h 1 hp hampD one_pos le_rfl 1 le_rfl driftCoeff hdrift_nn le_rfl)
  obtain ⟨N, hN_s, hN_d, hN_m, hN_k, hpurchased⟩ :=
    frozen_normal_chart_of_local_map tensor met hpos order hlam_pos hrowCost_nn hG_scaled_nn
      hC_proj_pos hG_C hpert base.reference (base.chart o) scale c tRad htRad_pos hinside
      U W hW1 h2t_W2 hdrift_le hsmoothG hinjG hU₀_norm hcenterInv' hrow1_jet hrowH_jet hproj_jet
  have hmin_eq : min tRad (1 / 2) = tRad := ((material_radius_entry stage).choose_spec h hp hampR).2.2.1
  have hpurchasedMin : PurchasedNormalRowBounds N met order (ball c tRad) (min tRad (1 / 2))
      rowCost inverseCost := by
    rwa [hmin_eq]
  obtain ⟨_, hsub8, hrows128⟩ := purchased_normal_rows_at_room_scale (stage := stage) N met order
    hp hampR c u hu hpurchasedMin
  exact ⟨N, hN_s, hN_d, hN_m, hN_k, hpurchasedMin, hrows128, hsub8⟩

omit [DecidableEq L] [CompactSpace M] [T2Space M] in
/-- Immediate corollary of `exists_frozen_room_normal_chart_and_purchased_rows`:
whenever `p.incomingExponent ≤ blockExponent stage / 5` (e.g., fresh / early states!) and
`order + 2 ≤ Q`, `W := p.width * h ^ (blocks stage).ε` satisfies `2 * tRad ≤ W ^ 2` AND all
curvature-jet hypotheses **automatically from `PhysicalCorrectionOrderAt` alone**! -/
theorem exists_frozen_room_normal_chart_of_low_incoming_exponent
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    (order : ℕ)
    {α L_map μ G_frame K_inv : ℝ}
    (ap : 0 < α) (mp : 0 < μ) (hG_nn : 0 ≤ G_frame) (hK_nn : 0 ≤ K_inv) :
    ∃ rowCost : ℝ, 0 ≤ rowCost ∧
    ∃ inverseCost : ℝ, 0 ≤ inverseCost ∧
    ∃ limit : Pos,
      ∀ (par : PhysicalFeedbackParameters n stage)
        (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
        (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock)
        (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
        (ρ : ℝ) (unit : μ ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
        {Q : ℕ},
        order + 2 ≤ Q →
        p.incomingExponent ≤ blockExponent stage / 5 →
        PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
        PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
          μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
        let h := base.amplitude
        let e := blockExponent stage
        let tRad := 33 * h ^ (e / 2 - e / 640)
        ∀ u : Pos, (u : ℝ) = tRad / 128 →
        ∀ (o : L) (c : X),
          ball c tRad ⊆ base.obs o →
        let localG := base.G ∘ ((base.chart o).symm : X → M)
        ∀ (U : CriticalEmbedding.E k →L[ℝ] Y), ‖U‖ ≤ G_frame →
        let refRaw := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp U
        let rawRow := physicalMaterialShapeRow tensor μ localG refRaw
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
        (∃ T : CriticalEmbedding.E k →L[ℝ] S, Function.RightInverse T (rawRow c) ∧ ‖T‖ ≤ K_inv) →
          ∃ N : NormalMeanChart S k base.reference (base.chart o) base.σ,
            N.stress = tensor ∧
            N.domain = ball c tRad ∧
            N.metric = (fun _ ↦ met) ∧
            (N.row c).ker = (rawRow c).ker ∧
            PurchasedNormalRowBounds N met order (ball c tRad) (min tRad (1 / 2))
              rowCost inverseCost ∧
            PurchasedNormalRowBounds N met order (ball c (128 * (u : ℝ))) (128 * (u : ℝ))
              rowCost inverseCost ∧
            closedBall c (8 * (u : ℝ)) ⊆ ball c (128 * (u : ℝ)) := by
  let H_curv : ℝ := |μ⁻¹| * max L_map 1
  have hH_nn : 0 ≤ H_curv := by positivity
  obtain ⟨rowCost, hrc, inverseCost, hic, limBase, hbase⟩ :=
    exists_frozen_room_normal_chart_and_purchased_rows (L := L) (M := M) (k := k) (stage := stage)
      tensor met hpos order ap mp hG_nn hH_nn hK_nn
  have hgap_exp : 0 < (blockExponent stage / 2 - blockExponent stage / 640) -
      2 * (blockExponent stage / 5 + blockExponent stage / 2048) := by
    have he := blockExponent_pos stage
    linarith only [he]
  let limSq : ℝ := fixedSourceThreshold 66
    ((blockExponent stage / 2 - blockExponent stage / 640) -
      2 * (blockExponent stage / 5 + blockExponent stage / 2048)) 1
  obtain ⟨hlimSq_pos, _, hlimSq_spec⟩ :=
    fixedSourceThreshold_spec (show (0 : ℝ) ≤ 66 by norm_num) hgap_exp one_pos
  refine ⟨rowCost, hrc, inverseCost, hic,
    ⟨min (limBase : ℝ) limSq, lt_min limBase.2 hlimSq_pos⟩, ?_⟩
  intro par atlas win centers scale hs blocks g Fstar sm ρ unit p phase0 tune0 Q hQ hinc
    hcorr hstd heps hamp base h e tRad u hu o c hball_obs localG U hU refRaw rawRow hcenterInv
  have hampB : p.amplitude ≤ (limBase : ℝ) := hamp.trans (min_le_left _ _)
  have hampS : h ≤ limSq := hamp.trans (min_le_right _ _)
  have hp : 0 < h := base.positive
  let W : Pos := ⟨p.width * h ^ (blocks stage).ε,
    mul_pos p.width_pos (Real.rpow_pos_of_pos hp _)⟩
  have hW1 : (W : ℝ) ≤ 1 := by
    dsimp only [W]
    calc
      p.width * h ^ (blocks stage).ε ≤ 1 * 1 :=
        mul_le_mul p.width_le_one (Real.rpow_le_one hp.le base.small (blocks stage).ε_pos.le)
          (Real.rpow_nonneg hp.le _) zero_le_one
      _ = 1 := one_mul 1
  have h2t_W2 : 2 * tRad ≤ (W : ℝ) ^ 2 := by
    have hW_eq : (W : ℝ) = h ^ (p.incomingExponent + (blocks stage).ε) := by
      dsimp only [W, PhysicalIterationState.width]
      exact (Real.rpow_add hp _ _).symm
    have hW2_eq : (W : ℝ) ^ 2 = h ^ (2 * (p.incomingExponent + (blocks stage).ε)) := by
      rw [hW_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    have hW2_ge : h ^ (2 * (e / 5 + e / 2048)) ≤ (W : ℝ) ^ 2 := by
      rw [hW2_eq, heps]
      exact Real.rpow_le_rpow_of_exponent_ge hp base.small (by linarith only [hinc])
    have h66 : h ^ ((e / 2 - e / 640) - 2 * (e / 5 + e / 2048)) * 66 ≤ 1 := by
      simpa only [one_mul, pow_one] using
        hlimSq_spec h 1 hp hampS one_pos le_rfl 1 le_rfl 66 (by norm_num) le_rfl
    have h66' : 2 * tRad ≤ h ^ (2 * (e / 5 + e / 2048)) := by
      have hpow_pos := Real.rpow_pos_of_pos hp (2 * (e / 5 + e / 2048))
      have hmul := mul_le_mul_of_nonneg_right h66 hpow_pos.le
      have hrew : h ^ ((e / 2 - e / 640) - 2 * (e / 5 + e / 2048)) * 66 *
          h ^ (2 * (e / 5 + e / 2048)) = 2 * tRad := by
        rw [mul_right_comm, ← Real.rpow_add hp]
        dsimp only [tRad, e]
        ring_nf
      rw [hrew, one_mul] at hmul
      exact hmul
    exact h66'.trans hW2_ge
  have hcurvW : ∀ j ≤ order + 1, ∀ z ∈ ball c tRad,
      (W : ℝ) ^ j * (|μ⁻¹| * ‖iteratedFDeriv ℝ (j + 2) localG z‖) ≤ H_curv := by
    intro j hj z hz
    have hglobal := hcorr.global_comparison_jets hs o z (hball_obs hz)
    cases j with
    | zero =>
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left ((hglobal.2.1 2 (by omega) (by omega)).trans (le_max_left _ _))
        (abs_nonneg _)
    | succ j' =>
      have hhigh := hglobal.2.2 (j' + 3) (by omega) (by omega)
      have hsub2 : j' + 3 - 2 = j' + 1 := by omega
      rw [hsub2] at hhigh
      calc
        (W : ℝ) ^ (j' + 1) * (|μ⁻¹| * ‖iteratedFDeriv ℝ (j' + 3) localG z‖)
            = |μ⁻¹| * ((W : ℝ) ^ (j' + 1) * ‖iteratedFDeriv ℝ (j' + 3) localG z‖) := by ring
        _ ≤ |μ⁻¹| * 1 := mul_le_mul_of_nonneg_left hhigh (abs_nonneg _)
        _ ≤ |μ⁻¹| * max L_map 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  exact hbase par atlas win centers scale hs blocks g Fstar sm ρ unit p phase0 tune0 (by omega)
    hcorr hstd heps hampB u hu o c hball_obs U hU hcenterInv W hW1 le_rfl h2t_W2 hcurvW

end PerRoomNormalChart

/-! ## Part C: Unified Round 5 Master Synthesis (Eliminating BOTH Obligations #1 and #3!) -/

section MasterSynthesis

variable {n k stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ ⊕ ℕ)

/-- **Unified Round 5 Master Bridge**:
Wires Part A (`exists_room_constant_spectral_draw_at_reached_site` + `pricedGridParameters_nine_sq_gap`)
and Part B (`exists_frozen_room_normal_chart_and_purchased_rows`) directly into Round 4's
`exists_pre_par_visible_blanks_of_primary_draw_rooms`.

Notice that **BOTH** Obligation #1 (per-room `NormalMeanChart` + `PurchasedNormalRowBounds` at
`min tRad (1/2)` and `128 * u`) **AND** Obligation #3 (bounded `fee = 0` constant covector draw
satisfying joint spectral separation across ALL visible 2..4-letter combinations) are now
**100% DISCHARGED**, while keeping `(A, rates, det)` strictly **BEFORE** `cost` and `par`! -/
theorem exists_pre_par_visible_blanks_of_frozen_normal_rooms
    {Test : Type*} [Fintype Test]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ Cov) (basis : Module.Basis (Fin n) ℝ X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hpos : ∀ q : S, q ≠ 0 → 0 < met q q)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ o, tsupport (atlas.part o) ⊆ win.window o)
    (collar : MaterialPhaseCollar atlas win.window)
    (dv : Test → ℕ) (power : Test → Pos)
    (positive : 0 < levels) (m₀ maxSheet maxSlot overlap : ℕ)
    {value δ₀ α L_map μ G_frame H_curv K_inv : ℝ}
    (hval : 0 < value) (hδ : 0 < δ₀) (ap : 0 < α) (mp : 0 < μ)
    (hG_nn : 0 ≤ G_frame) (hH_nn : 0 ≤ H_curv) (hK_nn : 0 ≤ K_inv) :
    let J := threeStageSourceOrderCap n stage m₀
    ∃ A : ℝ, 1 ≤ A ∧
    ∃ rates : MixedInverseRates,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (cost : NativeGridSeedCosts),
      (∀ i : Fin 3, 2 * det ≤ (cost.det i : ℝ)) →
      2 * (n : ℝ) ≤ (cost.primaryCount.loss : ℝ) →
    ∀ (second third : ℝ≥0),
      let rawRates : Fin 3 → MixedInverseRates := fun _ ↦ rates
      let middle := RegisteredGridSpectrum.historyFineReturnBook cost 0 second
      let last := RegisteredGridSpectrum.historyFineReturnBook middle 1 third
      let par := pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀
        rawRates cost
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates middle = par ∧
      pricedGridParameters (κ := Reg) (q := k) tensor dual basis atlas win stage m₀ rawRates last = par ∧
      ∃ limit : Pos,
        ∀ (centers : L → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock)
          (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
          (Fstar : M → Y) (sm : ContMDiff IM IY ∞ Fstar)
          (ρ : ℝ) (unit : μ ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phase0 : L → Reg → X → ℝ) (tune0 : L → Reg → ℝ)
          {Q : ℕ},
          J + 1 ≤ Q →
          PhysicalCorrectionOrderAt atlas centers scale blocks g Fstar μ L_map α ρ stage Q p →
          PhysicalIterationStandard atlas centers scale hs blocks g Fstar ((scale : ℝ) * μ) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          let base := physicalMixedSite atlas win centers scale hs (blocks stage) g Fstar sm
            μ mp unit stage par.β par.beta_pos.le par.fine_width p phase0 tune0
          let h := base.amplitude
          let e := blockExponent stage
          let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
          let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
            mul_pos (d t).property (Real.rpow_pos_of_pos base.positive _)⟩ : Pos)
          let tRad := 33 * h ^ (e / 2 - e / 640)
          ∀ u : Pos, (u : ℝ) = tRad / 128 →
          ∀ {cnt : ℕ} {Room : Type*} [Fintype Room]
            (index : Fin cnt ≃ Room) (owner : Room → L) (center : Room → X)
            (K : Room → Set X) (compact : ∀ r, IsCompact (K r)) (sheets slots : Room → ℕ),
          (∀ r, sheets r ≤ maxSheet) → (∀ r, slots r ≤ maxSlot) →
          (∀ r, K r ⊆ closedBall (center r) (16 * (u : ℝ))) →
          (∀ r, ball (center r) tRad ⊆ base.obs (owner r)) →
          (∀ r, closedBall (center r) (8 * (u : ℝ)) ⊆
            (base.chart (owner r)).target ∩ (base.chart (owner r)).symm ⁻¹' base.window (owner r)) →
          (∀ x, (Finset.univ.filter (fun r ↦ x ∈ tsupport
            (materialPhysicalBump (base.chart (owner r)) (center r) u))).card ≤ overlap) →
          ∀ (U_frame : Room → CriticalEmbedding.E k →L[ℝ] Y), (∀ r, ‖U_frame r‖ ≤ G_frame) →
          (∀ r,
            let localG := base.G ∘ ((base.chart (owner r)).symm : X → M)
            let refRaw := fun z ↦ (firstJetNormal (fderiv ℝ localG z)).starProjection.comp (U_frame r)
            let rawRow := physicalMaterialShapeRow tensor μ localG refRaw
              (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
            (∃ T : CriticalEmbedding.E k →L[ℝ] S,
              Function.RightInverse T (rawRow (center r)) ∧ ‖T‖ ≤ K_inv) ∧
            ∃ (oldC : (rawRow (center r)).ker ≃ₗᵢ[ℝ] X) (v : Cov), ‖v‖ ≤ 1 ∧
              δ₀ ≤ |(materialGridCenterMatrix tensor dual basis (rawRow (center r)) oldC v).det|) →
          ∀ (W : Pos), (W : ℝ) ≤ 1 → (W : ℝ) ≤ p.width * h ^ (blocks stage).ε →
            2 * tRad ≤ (W : ℝ) ^ 2 →
            (∀ r, ∀ j ≤ J + 1, ∀ z ∈ ball (center r) tRad,
              (W : ℝ) ^ j *
                (|μ⁻¹| * ‖iteratedFDeriv ℝ (j + 2) (base.G ∘ ((base.chart (owner r)).symm : X → M)) z‖)
                ≤ H_curv) →
          ∀ (family : Fin levels → PhysicalBand n M) (s atom : Fin levels → ℝ), (∀ t, 0 ≤ s t) →
          let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
          let bank := fun t ↦ HistoryLayerLabels (fun i ↦ K (index i)) (fun i ↦ compact (index i))
            (fun i ↦ sheets (index i)) (fun i ↦ slots (index i)) (step t)
          let Key := Σ t, bank t
          let roomOf := fun a : Key ↦ index a.2.1
          let ownerOf := fun a : Key ↦ owner (roomOf a)
          let centerOf := fun a : Key ↦ center (roomOf a)
          let pointOf := fun a : Key ↦ physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
          let U := PhysicalBand.total family s
          (∀ a : Key, pointOf a ∈ closedBall (centerOf a) (4 * (u : ℝ))) →
          (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
              (body : Fin (family t).count → Set M), ∀ j,
            let y := locate j
            let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
            (IsClosed (body j) ∧ body j ⊆ base.window (owner y.1) ∧
              tsupport ((family t).primary.realPosition j) ⊆ body j ∧
              tsupport ((family t).primary.imagPosition j) ⊆ body j ∧
              z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
              ∀ x ∈ body j, ‖base.chart (owner y.1) x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
            (family t).wavelength j = (d t : ℝ) ^ 2 ∧
            ∃ (m : ℝ) (f g : M → Y),
              m ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
              (family t).primary.realPosition j = Real.sqrt m • f ∧
              (family t).primary.imagPosition j = Real.sqrt m • g ∧
              tsupport f ⊆ body j ∧ tsupport g ⊆ body j) →
          ∃ (slot : ∀ t, Fin (family t).count ↪ bank t) (draw : Key → X → Cov),
          let idx := historyRetainedIndex family slot
          let src := fun j ↦ ownerOf (idx j)
          let letter := fun j ↦ draw (idx j) (pointOf (idx j))
          let offset := fun j ↦ -(letter j (pointOf (idx j)))
          let φ := historyPad (fun j ↦
            (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
          let tune := historyPad (PhysicalBand.wave family) 1
          let site := base.withMaterialPhases φ tune
          let roomCap := normalRegionCount n (Fintype.card L) overlap
          let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
          (∀ a q₀, ‖draw a q₀‖ ≤ value) ∧
          ∃ cover : MixedPrimaryCover site U,
            cover.source = src ∧
            (∀ j, cover.primary j = Sum.inl j.val) ∧
            cover.countRate = count.coefficient ∧
            (cover.loss : ℝ) = (count.loss : ℝ) * (par.β + par.η) ∧
            ∀ (origins : L → X),
            let mesh := coarseBlockMesh stage site.positive
            let box := standardQuadraticGridBox site.atlas site.center site.scale origins mesh
            let enough := standardQuadraticGridBox_spec site.atlas site.center site.scale origins mesh
            let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
            RegisteredGridSpectrum.roomPaletteBound base φ tune
              (standardQuadraticGridSpectrum site U cover.hasLetterOrder origins mesh) cover ∧
            ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
              (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
              (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
            let G := historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC
            let labelG := mixedGridLabel G.labels
            let cellG := mixedGridCell G.labels
            let ownG := fun a ↦ G.origin (cellG a)
            let orderₛ := quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n stage) i
            RegisteredGridSpectrum.roomPaletteBound base φ tune G cover ∧
            (mesh : ℝ) ≤ 1 ∧
            (∀ x : ℝ, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh) ∧
            ((∀ a, (labelG a).support.card ≤ 1) ∨
              ∃ shape : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S X n k,
                ∀ a, 2 ≤ (labelG a).support.card →
                  let W₀ := mixedGridWord site G.labels G.origin shape a
                  rates.buffered.words tensor dual basis
                    ({W₀.blank with seed := 1} : MixedIntegerWord Reg L S X n k)
                    (site.chart (ownG a)) site.G site.slope h orderₛ ∧
                  W₀.domain ∩ tsupport (fun y ↦ G.partition (cellG a) ((site.chart (ownG a)).symm y))
                    ⊆ W₀.outerBody ∧
                  G.body (cellG a) ⊆ W₀.domain ∧
                  (site.chart (ownG a)).symm '' W₀.outerBody ⊆ site.window (ownG a) ∧
                  W₀.exponent = e + 2 * par.β ∧
                  h ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W₀.determinant ∧
                  h ^ par.detLoss ≤ (middle.buffered.det i : ℝ) * W₀.determinant ∧
                  h ^ par.detLoss ≤ (last.buffered.det i : ℝ) * W₀.determinant ∧
                  W₀.samples = G.body (cellG a)) := by
  intro J
  obtain ⟨rowCost, hrc, inverseCost, hic, limRoom, hroom⟩ :=
    exists_frozen_room_normal_chart_and_purchased_rows (L := L) (M := M) (k := k) (stage := stage)
      tensor met hpos J ap mp hG_nn hH_nn hK_nn
  obtain ⟨A, hA1, rates, stable, det, hdet1, hblanks⟩ :=
    exists_pre_par_visible_blanks_of_primary_draw_rooms (k := k) (stage := stage) (levels := levels)
      tensor dual basis atlas win carried collar dv power positive m₀ maxSheet maxSlot overlap
      (fee := 0) (value := value) (row := rowCost) (inverse := inverseCost) (α := α) (L_map := L_map)
      le_rfl hval.le hrc hic ap
  refine ⟨A, hA1, rates, stable, det, hdet1, ?_⟩
  intro cost hdet hloss second third rawRates middle last par
  obtain ⟨hmid, hlast, limBlanks, hblanksAt⟩ := hblanks cost hdet second third
  have hgap : 9 * (n : ℝ) ^ 2 * par.β < par.η :=
    pricedGridParameters_nine_sq_gap (k := k) (stage := stage)
      tensor dual basis atlas win m₀ rawRates cost hloss
  obtain ⟨limSpec, hspecAt⟩ :=
    exists_room_constant_spectral_draw_at_reached_site (k := k) (stage := stage) (levels := levels)
      (L := L) (M := M) tensor dual basis par positive hA1 hval hδ hrc hic
      overlap maxSheet maxSlot hgap
  refine ⟨hmid, hlast,
    ⟨min (min (limRoom : ℝ) (limBlanks : ℝ)) (limSpec : ℝ),
      lt_min (lt_min limRoom.2 limBlanks.2) limSpec.2⟩, ?_⟩
  intro centers scale hs blocks g Fstar sm ρ unit p phase0 tune0 Q hQ hcorr hstd heps hamp
    base h e d step tRad u hu cnt Room _ index owner center K compact sheets slots
    hsh hsl hKsub hball_obs hbuf8 hmany U_frame hU_frame hroomCenter W hW1 hWw h2t_W2 hcurvW
    family s atom hsn label bank Key roomOf ownerOf centerOf pointOf U hpt4 hret
  have hampR : p.amplitude ≤ (limRoom : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hampB : p.amplitude ≤ (limBlanks : ℝ) :=
    hamp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hampS : base.amplitude ≤ (limSpec : ℝ) := hamp.trans (min_le_right _ _)
  have hroomCharts : ∀ r : Room,
      ∃ N : NormalMeanChart S k base.reference (base.chart (owner r)) base.σ,
        N.stress = tensor ∧
        N.domain = ball (center r) tRad ∧
        N.metric = (fun _ ↦ met) ∧
        (N.row (center r)).ker =
          (physicalMaterialShapeRow tensor μ (base.G ∘ ((base.chart (owner r)).symm : X → M))
            (fun z ↦ (firstJetNormal (fderiv ℝ (base.G ∘ ((base.chart (owner r)).symm : X → M)) z)).starProjection.comp (U_frame r))
            (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) (center r)).ker ∧
        PurchasedNormalRowBounds N met J (ball (center r) tRad) (min tRad (1 / 2))
          rowCost inverseCost ∧
        PurchasedNormalRowBounds N met J (ball (center r) (128 * (u : ℝ))) (128 * (u : ℝ))
          rowCost inverseCost ∧
        closedBall (center r) (8 * (u : ℝ)) ⊆ ball (center r) (128 * (u : ℝ)) :=
    fun r ↦ hroom par atlas win centers scale hs blocks g Fstar sm ρ unit p phase0 tune0 hQ
      hcorr hstd heps hampR u hu (owner r) (center r) (hball_obs r) (U_frame r) (hU_frame r)
      (hroomCenter r).1 W hW1 hWw h2t_W2 (hcurvW r)
  choose N hN_stress hN_dom hN_met hN_ker hN_rowsMin hN_rows128 hN_sub8 using hroomCharts
  have hcenterNondeg : ∀ r : Room,
      ∃ (oldC : ((N r).row (center r)).ker ≃ₗᵢ[ℝ] X) (v : Cov), ‖v‖ ≤ 1 ∧
        δ₀ ≤ |(materialGridCenterMatrix tensor dual basis ((N r).row (center r)) oldC v).det| := by
    intro r
    obtain ⟨oldRaw, v, hv, hdetRaw⟩ := (hroomCenter r).2
    let eqKer : ((N r).row (center r)).ker ≃ₗᵢ[ℝ] _ :=
      LinearIsometryEquiv.ofEq _ _ (hN_ker r)
    refine ⟨eqKer.trans oldRaw, v, hv, ?_⟩
    have hmat : materialGridCenterMatrix tensor dual basis ((N r).row (center r)) (eqKer.trans oldRaw) v =
        materialGridCenterMatrix tensor dual basis _ oldRaw v := by
      ext i j
      rfl
    rwa [hmat]
  choose oldCenter vCenter hvCenter hdetCenter using hcenterNondeg
  have hptIso : ∀ a : Key, Nonempty (((N (roomOf a)).row (pointOf a)).ker ≃ₗᵢ[ℝ] X) := by
    intro a
    let r := roomOf a
    have hpt_in : pointOf a ∈ (N r).domain := by
      rw [hN_dom r]
      have h1 : pointOf a ∈ closedBall (center r) (8 * (u : ℝ)) :=
        closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ)) (hpt4 a)
      have h128 : 128 * (u : ℝ) = tRad := by rw [hu]; ring
      have h2 := hN_sub8 r h1
      rwa [h128] at h2
    have hc_in : center r ∈ (N r).domain := by
      rw [hN_dom r]
      exact mem_ball_self (mul_pos (by norm_num) (Real.rpow_pos_of_pos base.positive _))
    exact ⟨(physicalKernelEuclideanRead ((N r).row (pointOf a)) ((N r).onto (pointOf a) hpt_in)).trans
      ((physicalKernelEuclideanRead ((N r).row (center r)) ((N r).onto (center r) hc_in)).symm.trans
        (oldCenter r))⟩
  let oldPt : ∀ a : Key, ((N (roomOf a)).row (pointOf a)).ker ≃ₗᵢ[ℝ] X := fun a ↦ (hptIso a).some
  have hmanyFin : ∀ x, (Finset.univ.filter (fun i : Fin cnt ↦ x ∈ tsupport
      (materialPhysicalBump (base.chart (owner (index i))) (center (index i)) u))).card ≤ overlap := by
    intro x
    refine le_trans ?_ (hmany x)
    refine Finset.card_le_card_of_injOn index ?_ index.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hN0_fin : ∀ i : Fin cnt,
      PurchasedNormalRowBounds (N (index i)) met 0 (ball (center (index i)) (128 * (u : ℝ)))
        (128 * (u : ℝ)) rowCost inverseCost ∧
      closedBall (center (index i)) (8 * (u : ℝ)) ⊆ ball (center (index i)) (128 * (u : ℝ)) ∧
      ball (center (index i)) (128 * (u : ℝ)) ⊆ (N (index i)).domain := by
    intro i
    have hrowsJ := hN_rows128 (index i)
    have h128 : 128 * (u : ℝ) = tRad := by rw [hu]; ring
    refine ⟨⟨fun z hz ↦ ?_, fun v hv Z hZ ↦ ?_⟩, hN_sub8 (index i), ?_⟩
    · have hf := hrowsJ.1 z hz
      exact ⟨hf.1, hf.2.1, hf.2.2.1, fun m hm ↦ hf.2.2.2 m (by omega)⟩
    · obtain ⟨hr, hfr, hfm⟩ := hrowsJ.2 v hv Z hZ
      exact ⟨⟨hr.1, fun m hm z hz ↦ hr.2 m (hm.trans (Nat.zero_le J)) z hz⟩,
             ⟨hfr.1, fun m hm z hz ↦ hfr.2 m (hm.trans (Nat.zero_le J)) z hz⟩,
             ⟨hfm.1, fun m hm z hz ↦ hfm.2 m (hm.trans (Nat.zero_le J)) z hz⟩⟩
    · rw [hN_dom (index i), h128]
  obtain ⟨draw, hdraw_smooth, hdraw_sep⟩ :=
    hspecAt base hampS u hu (fun i : Fin cnt ↦ owner (index i)) (fun i : Fin cnt ↦ center (index i))
      (fun i : Fin cnt ↦ K (index i)) (fun i : Fin cnt ↦ compact (index i))
      (fun i : Fin cnt ↦ sheets (index i)) (fun i : Fin cnt ↦ slots (index i))
      (fun i ↦ hsh (index i)) (fun i ↦ hsl (index i)) (fun i ↦ hKsub (index i))
      (fun i ↦ hbuf8 (index i)) hmanyFin (fun a ↦ closedBall (centerOf a) (8 * (u : ℝ)))
      (fun i : Fin cnt ↦ N (index i)) met (fun i : Fin cnt ↦ ball (center (index i)) (128 * (u : ℝ)))
      (fun i : Fin cnt ↦ oldCenter (index i)) oldPt hpt4 hN0_fin
      (fun i ↦ ⟨vCenter (index i), hvCenter (index i), hdetCenter (index i)⟩)
  obtain ⟨slot, cover, hsrc, hprim, hrate, hlossCov, hrest⟩ :=
    hblanksAt centers scale hs blocks g Fstar sm μ ρ mp unit p phase0 tune0 le_rfl (by omega)
      hcorr hstd heps hampB u hu index owner center K compact sheets slots hsh hsl hbuf8 hmany
      family s atom hsn (fun a ↦ closedBall (centerOf a) (8 * (u : ℝ))) draw N met oldPt
      (fun _ ↦ Subset.rfl)
      (fun r ↦ ⟨hN_stress r, by rw [hN_dom r], hN_rowsMin r⟩)
      (fun a ↦ ⟨fun q₀ _ ↦ (hdraw_smooth a q₀).1, fun q₀ _ ↦ (hdraw_smooth a q₀).2.1,
        fun q₀ _ ↦ (hdraw_smooth a q₀).2.2⟩)
      hdraw_sep hret
  exact ⟨slot, draw, fun a q₀ ↦ (hdraw_smooth a q₀).2.1, cover, hsrc, hprim, hrate, hlossCov, hrest⟩

end MasterSynthesis

end CriticalEmbedding.Convergence
end
