import CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

/-!
# Quantitative Pre-State Bounds for Normalized Transport Histories (`normalizeHistory b vs`)

Closes the inductive algebraic norm chain feeding `M_fs := C_hist * (1 + gap⁻¹)^S` into
`Neon2QuantitativeTransportBounds.universal_nativeTaylor_lowered_price` and
`universal_cut_stress_and_column_price`:

1. **Section 1 — `polyCutNorm` Polynomial Algebra**:
   Elementary quantitative bounds on `polyCutNorm D` under `0`, `-`, `+`, `•`, `C c *`,
   `Finset.sum`, degree monotonicity, `X i *`, `pderiv i`, multiplication `p * q`,
   `envelopeRow`, and `entryTaylor` / `matrixTaylor`.

2. **Section 2 — Uniform `O(1)` Bound for `normalizedOperator b (stressOperators ...)`**:
   Proves `exists_normalizedStress_opNorm_bound`: whenever `fderiv ℝ carrier`, `direction`, and
   `connection` satisfy weighted derivative bounds at width `b ≤ 1`, every operator
   `normalizedOperator (b : ℂ) (stressOperators 1 H z car con dir) k` (`1 ≤ k ≤ S + 2`) has
   `polyCutNorm` operator norm bounded by a PURE Stage-A constant `M_Q` (ZERO `b⁻¹` blowup!).

3. **Section 3 — Inductive `C_hist * (1 + gap⁻¹)^S` Bound for `normalizedCoefficients`**:
   Combines `exists_transportPair_opNorm_bound` with Section 2 by induction on `j ≤ S` to prove
   `exists_normalizedCoefficients_opNorm_bound` and its corollary
   `exists_normalizeHistory_transportCoefficients_bound`, delivering an explicit pure Stage-A
   constant `C_hist ≥ 1` such that every entry of `normalizeHistory (b : ℂ) (transportCoefficients ... S R)`
   has `totalDegree ≤ 3 * S` and `polyCutNorm (3 * S) ≤ C_hist * (1 + gap⁻¹)^S`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Set Function Filter Metric MvPolynomial Matrix
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace ComplexConjugate
open scoped ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds

open CriticalEmbedding CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds

/-! ## Section 1: Elementary `polyCutNorm` Algebra -/

section PolyCutAlgebra

variable {n : ℕ}

private lemma l2_le_sum_norm {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) :
    ‖v‖ ≤ ∑ i : α, ‖v i‖ := by
  have hSq : ‖v‖ ^ 2 ≤ (∑ i : α, ‖v i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hNonneg : ∀ i ∈ (Finset.univ : Finset α), (0 : ℝ) ≤ ‖v i‖ := fun i _ => norm_nonneg _
    exact Finset.sum_sq_le_sq_sum_of_nonneg hNonneg
  nlinarith [norm_nonneg v, Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset α)) => norm_nonneg (v i))]

private lemma l2_le_card_mul_sup {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) {M : ℝ}
    (_hM : 0 ≤ M) (h : ∀ i : α, ‖v i‖ ≤ M) :
    ‖v‖ ≤ (Fintype.card α : ℝ) * M := by
  calc
    ‖v‖ ≤ ∑ i : α, ‖v i‖ := l2_le_sum_norm v
    _ ≤ ∑ _i : α, M := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card α : ℝ) * M := by simp

theorem polyCutNorm_zero (dDeg : ℕ) : polyCutNorm (n := n) dDeg 0 = 0 := by
  unfold polyCutNorm
  have h0 : WithLp.toLp 2 (fun e : CutExp n dDeg => (0 : MvPolynomial (Fin n) ℂ).coeff (cutExpToFinsupp e)) = 0 := by
    ext e; simp
  rw [h0, norm_zero]

theorem polyCutNorm_neg (dDeg : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutNorm dDeg (-p) = polyCutNorm dDeg p := by
  unfold polyCutNorm
  have hNeg : WithLp.toLp 2 (fun e : CutExp n dDeg => (-p).coeff (cutExpToFinsupp e)) =
      -WithLp.toLp 2 (fun e : CutExp n dDeg => p.coeff (cutExpToFinsupp e)) := by
    ext e; simp
  rw [hNeg, norm_neg]

theorem polyCutNorm_add_le (dDeg : ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    polyCutNorm dDeg (p + q) ≤ polyCutNorm dDeg p + polyCutNorm dDeg q := by
  unfold polyCutNorm
  have hAdd : WithLp.toLp 2 (fun e : CutExp n dDeg => (p + q).coeff (cutExpToFinsupp e)) =
      WithLp.toLp 2 (fun e : CutExp n dDeg => p.coeff (cutExpToFinsupp e)) +
      WithLp.toLp 2 (fun e : CutExp n dDeg => q.coeff (cutExpToFinsupp e)) := by
    ext e; simp
  rw [hAdd]
  exact norm_add_le _ _

theorem polyCutNorm_smul (dDeg : ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutNorm dDeg (c • p) = ‖c‖ * polyCutNorm dDeg p := by
  unfold polyCutNorm
  have hSmul : WithLp.toLp 2 (fun e : CutExp n dDeg => (c • p).coeff (cutExpToFinsupp e)) =
      c • WithLp.toLp 2 (fun e : CutExp n dDeg => p.coeff (cutExpToFinsupp e)) := by
    ext e; simp
  rw [hSmul, norm_smul]

theorem polyCutNorm_C_mul (dDeg : ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutNorm dDeg (C c * p) = ‖c‖ * polyCutNorm dDeg p := by
  rw [← smul_eq_C_mul, polyCutNorm_smul]

theorem polyCutNorm_one (dDeg : ℕ) : polyCutNorm (n := n) dDeg 1 = 1 := by
  unfold polyCutNorm
  let e0 : CutExp n dDeg := ⟨fun _ => ⟨0, Nat.succ_pos dDeg⟩, by simp⟩
  have h0 : cutExpToFinsupp e0 = 0 := by ext i; rfl
  have hSq : ‖WithLp.toLp 2 (fun e : CutExp n dDeg => (1 : MvPolynomial (Fin n) ℂ).coeff (cutExpToFinsupp e))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single e0]
    · simp [h0]
    · intro e _ hne
      have hne0 : cutExpToFinsupp e ≠ 0 := fun h => hne (cutExpToFinsupp_injective (h.trans h0.symm))
      simp [coeff_one, hne0.symm]
    · intro h; exact (h (Finset.mem_univ e0)).elim
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun e : CutExp n dDeg => (1 : MvPolynomial (Fin n) ℂ).coeff (cutExpToFinsupp e)))]

theorem polyCutNorm_sum_le {«ι» : Type*} (s : Finset «ι») (dDeg : ℕ) (f : «ι» → MvPolynomial (Fin n) ℂ) :
    polyCutNorm dDeg (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyCutNorm dDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCutNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyCutNorm_add_le dDeg _ _).trans (add_le_add le_rfl ih)

theorem polyCutNorm_eq_of_deg {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ D₁) :
    polyCutNorm D₂ p = polyCutNorm D₁ p := by
  unfold polyCutNorm
  have hSq :
      ‖WithLp.toLp 2 (fun e : CutExp n D₂ => p.coeff (cutExpToFinsupp e))‖ ^ 2 =
      ‖WithLp.toLp 2 (fun e : CutExp n D₁ => p.coeff (cutExpToFinsupp e))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let lift : CutExp n D₁ → CutExp n D₂ := fun e =>
      ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (e.val i).isLt).trans h)⟩,
        e.property.trans h⟩
    have hInj : Function.Injective lift := by
      intro e₁ e₂ he
      apply Subtype.ext; funext i; apply Fin.ext
      exact congrArg (fun e : CutExp n D₂ => (e.val i).val) he
    have hZero : ∀ e ∈ (Finset.univ : Finset (CutExp n D₂)), e ∉ Finset.univ.image lift →
        ‖p.coeff (cutExpToFinsupp e)‖ ^ 2 = 0 := by
      intro e _ hNot
      have hGt : ¬ ∑ i : Fin n, (e.val i).val ≤ D₁ := by
        intro hLe
        apply hNot
        let e₁ : CutExp n D₁ :=
          ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le
            ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hLe)⟩, hLe⟩
        refine Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext i; apply Fin.ext; rfl
      have h0 : p.coeff (cutExpToFinsupp e) = 0 := by
        by_contra hne
        have hdeg := (le_totalDegree (mem_support_iff.mpr hne)).trans hp
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        exact hGt hdeg
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift)) hZero]
    rw [Finset.sum_image (fun a _ b _ hab => hInj hab)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hF : cutExpToFinsupp (lift e) = cutExpToFinsupp e := by ext i; rfl
    rw [hF]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun e : CutExp n D₂ => p.coeff (cutExpToFinsupp e))),
    norm_nonneg (WithLp.toLp 2 (fun e : CutExp n D₁ => p.coeff (cutExpToFinsupp e)))]

theorem polyCutNorm_mono_le {D₁ D₂ : ℕ} (_h : D₁ ≤ D₂) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ D₁) :
    polyCutNorm D₂ p ≤ (Fintype.card (CutExp n D₂) : ℝ) * polyCutNorm D₁ p := by
  unfold polyCutNorm
  exact l2_le_card_mul_sup _ (polyCutNorm_nonneg D₁ p) fun e => coeff_norm_le_polyCutNorm_of_deg hp _

theorem polyCutNorm_mul_le (D₁ D₂ : ℕ) {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ D₁) (hq : q.totalDegree ≤ D₂) :
    polyCutNorm (D₁ + D₂) (p * q) ≤
      (Fintype.card (CutExp n (D₁ + D₂)) : ℝ) * (Fintype.card (CutExp n D₁) : ℝ) *
        polyCutNorm D₁ p * polyCutNorm D₂ q := by
  unfold polyCutNorm
  have hEntry (e : CutExp n (D₁ + D₂)) :
      ‖(p * q).coeff (cutExpToFinsupp e)‖ ≤
        (Fintype.card (CutExp n D₁) : ℝ) * polyCutNorm D₁ p * polyCutNorm D₂ q := by
    rw [coeff_mul]
    let S := (Finset.antidiagonal (cutExpToFinsupp e)).filter (fun x => x.1.sum (fun _ k => k) ≤ D₁)
    have hEqSum :
        (∑ x ∈ Finset.antidiagonal (cutExpToFinsupp e), p.coeff x.1 * q.coeff x.2) =
          ∑ x ∈ S, p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hNot => ?_
      have hGt : ¬ x.1.sum (fun _ k => k) ≤ D₁ := fun h => hNot (Finset.mem_filter.mpr ⟨hx, h⟩)
      have h0 : p.coeff x.1 = 0 := by
        by_contra hne
        exact hGt ((le_totalDegree (mem_support_iff.mpr hne)).trans hp)
      rw [h0, zero_mul]
    rw [hEqSum]
    have hCardS : S.card ≤ Fintype.card (CutExp n D₁) := by
      let mapS : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → CutExp n D₁ := fun x =>
        if hx : ∑ i : Fin n, x.1 i ≤ D₁ then
          ⟨fun i => ⟨x.1 i, Nat.lt_succ_of_le
            ((Finset.single_le_sum (fun j _ => Nat.zero_le (x.1 j)) (Finset.mem_univ i)).trans hx)⟩, hx⟩
        else ⟨fun _ => ⟨0, Nat.succ_pos D₁⟩, by simp⟩
      have hInjOn : Set.InjOn mapS (S : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
        intro x hx y hy hEq
        have hx1 : ∑ i : Fin n, x.1 i ≤ D₁ := by
          have := (Finset.mem_filter.mp hx).2
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        have hy1 : ∑ i : Fin n, y.1 i ≤ D₁ := by
          have := (Finset.mem_filter.mp hy).2
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        simp only [mapS, hx1, hy1, ↓reduceDIte] at hEq
        have hFst : x.1 = y.1 := by
          ext i; exact congrArg (fun c : CutExp n D₁ => (c.val i).val) hEq
        have hxSum : x.1 + x.2 = cutExpToFinsupp e := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
        have hySum : y.1 + y.2 = cutExpToFinsupp e := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
        have hSnd : x.2 = y.2 := by
          rw [hFst] at hxSum
          exact add_left_cancel (hxSum.trans hySum.symm)
        exact Prod.ext hFst hSnd
      calc
        S.card = (S.image mapS).card := (Finset.card_image_of_injOn hInjOn).symm
        _ ≤ Fintype.card (CutExp n D₁) := Finset.card_le_univ _
    calc
      ‖∑ x ∈ S, p.coeff x.1 * q.coeff x.2‖
        ≤ ∑ x ∈ S, ‖p.coeff x.1 * q.coeff x.2‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ S, polyCutNorm D₁ p * polyCutNorm D₂ q := Finset.sum_le_sum fun x _ => by
          rw [norm_mul]
          exact mul_le_mul (coeff_norm_le_polyCutNorm_of_deg hp x.1)
            (coeff_norm_le_polyCutNorm_of_deg hq x.2) (norm_nonneg _) (polyCutNorm_nonneg D₁ p)
      _ = (S.card : ℝ) * (polyCutNorm D₁ p * polyCutNorm D₂ q) := by simp
      _ ≤ (Fintype.card (CutExp n D₁) : ℝ) * (polyCutNorm D₁ p * polyCutNorm D₂ q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCardS)
            (mul_nonneg (polyCutNorm_nonneg D₁ p) (polyCutNorm_nonneg D₂ q))
      _ = (Fintype.card (CutExp n D₁) : ℝ) * polyCutNorm D₁ p * polyCutNorm D₂ q := by ring
  calc
    ‖WithLp.toLp 2 (fun e : CutExp n (D₁ + D₂) => (p * q).coeff (cutExpToFinsupp e))‖
      ≤ (Fintype.card (CutExp n (D₁ + D₂)) : ℝ) *
          ((Fintype.card (CutExp n D₁) : ℝ) * polyCutNorm D₁ p * polyCutNorm D₂ q) :=
        l2_le_card_mul_sup _
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (polyCutNorm_nonneg D₁ p)) (polyCutNorm_nonneg D₂ q)) hEntry
    _ = (Fintype.card (CutExp n (D₁ + D₂)) : ℝ) * (Fintype.card (CutExp n D₁) : ℝ) *
          polyCutNorm D₁ p * polyCutNorm D₂ q := by ring

theorem polyCutNorm_pderiv_le (dDeg : ℕ) (i : Fin n) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ dDeg) :
    polyCutNorm dDeg (pderiv i p) ≤
      (Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := by
  unfold polyCutNorm
  have hEntry (e : CutExp n dDeg) :
      ‖(pderiv i p).coeff (cutExpToFinsupp e)‖ ≤ ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := by
    rw [coeff_pderiv, norm_mul]
    have hCoeff := coeff_norm_le_polyCutNorm_of_deg hp (cutExpToFinsupp e + Finsupp.single i 1)
    have hEi : ((cutExpToFinsupp e i : ℝ) + 1) ≤ (dDeg : ℝ) + 1 := by
      have h1 : (e.val i).val ≤ dDeg := Nat.lt_succ_iff.mp (e.val i).isLt
      exact_mod_cast Nat.add_le_add_right h1 1
    have hNormCast : ‖((cutExpToFinsupp e i : ℂ) + 1)‖ ≤ (dDeg : ℝ) + 1 := by
      have hEq : ((cutExpToFinsupp e i : ℂ) + 1) = (((cutExpToFinsupp e i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hEi
    calc
      ‖p.coeff (cutExpToFinsupp e + Finsupp.single i 1)‖ * ‖((cutExpToFinsupp e i : ℂ) + 1)‖
        ≤ polyCutNorm dDeg p * ((dDeg : ℝ) + 1) := mul_le_mul hCoeff hNormCast (norm_nonneg _) (polyCutNorm_nonneg dDeg p)
      _ = ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := mul_comm _ _
  calc
    ‖WithLp.toLp 2 (fun e : CutExp n dDeg => (pderiv i p).coeff (cutExpToFinsupp e))‖
      ≤ (Fintype.card (CutExp n dDeg) : ℝ) * (((dDeg : ℝ) + 1) * polyCutNorm dDeg p) :=
        l2_le_card_mul_sup _ (mul_nonneg (by positivity) (polyCutNorm_nonneg dDeg p)) hEntry
    _ = (Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := by ring

theorem polyCutNorm_X_le (dDeg : ℕ) (_hD : 1 ≤ dDeg) (i : Fin n) :
    polyCutNorm (n := n) dDeg (X i) ≤ (Fintype.card (CutExp n dDeg) : ℝ) := by
  unfold polyCutNorm
  have h1 := l2_le_card_mul_sup (WithLp.toLp 2 (fun e : CutExp n dDeg => (X i : MvPolynomial (Fin n) ℂ).coeff (cutExpToFinsupp e)))
    zero_le_one fun e => by
      simp only [coeff_X]
      split_ifs <;> simp
  simpa only [mul_one] using h1

theorem polyCutNorm_X_mul_le (dDeg : ℕ) (i : Fin n) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ dDeg) :
    polyCutNorm (dDeg + 1) (X i * p) ≤
      (Fintype.card (CutExp n (dDeg + 1)) : ℝ) * (Fintype.card (CutExp n 1) : ℝ) *
        (Fintype.card (CutExp n 1) : ℝ) * polyCutNorm dDeg p := by
  have hXdeg : (X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 := by rw [totalDegree_X]
  have hMul := polyCutNorm_mul_le 1 dDeg hXdeg hp
  have hComm : 1 + dDeg = dDeg + 1 := Nat.add_comm 1 dDeg
  rw [hComm] at hMul
  have hXnorm := polyCutNorm_X_le (n := n) 1 le_rfl i
  calc
    polyCutNorm (dDeg + 1) (X i * p)
      ≤ (Fintype.card (CutExp n (dDeg + 1)) : ℝ) * (Fintype.card (CutExp n 1) : ℝ) *
          polyCutNorm 1 (X i) * polyCutNorm dDeg p := hMul
    _ ≤ (Fintype.card (CutExp n (dDeg + 1)) : ℝ) * (Fintype.card (CutExp n 1) : ℝ) *
          (Fintype.card (CutExp n 1) : ℝ) * polyCutNorm dDeg p := by
        refine mul_le_mul_of_nonneg_right ?_ (polyCutNorm_nonneg dDeg p)
        exact mul_le_mul_of_nonneg_left hXnorm (by positivity)

theorem polyCutNorm_envelopeRow_le (H : Matrix (Fin n) (Fin n) ℂ) {M_H : ℝ} (hMH : 0 ≤ M_H)
    (hH : ∀ a l, ‖H a l‖ ≤ M_H) (dDeg : ℕ) (i : Fin n) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree ≤ dDeg) :
    let cP := (Fintype.card (CutExp n (dDeg + 1)) : ℝ)
    let c1 := (Fintype.card (CutExp n 1) : ℝ)
    polyCutNorm (dDeg + 1) (envelopeRow 1 H i p) ≤
      (Real.sqrt 2 * cP * (Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) +
        (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * cP * c1 ^ 2) * polyCutNorm dDeg p := by
  intro cP c1
  unfold envelopeRow
  have hSq2 : ‖(Real.sqrt (2 * 1) : ℂ)‖ = Real.sqrt 2 := by
    rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hSq2Inv : ‖Complex.I * (Real.sqrt (2 * 1) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [mul_one, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hPderivDeg : (pderiv i p).totalDegree ≤ dDeg := by
    apply Finset.sup_le; intro e he
    have hnz : (pderiv i p).coeff e ≠ 0 := mem_support_iff.mp he
    rw [coeff_pderiv] at hnz
    have hnz' : p.coeff (e + Finsupp.single i 1) ≠ 0 := fun h => hnz (by rw [h, zero_mul])
    have h := (le_totalDegree (mem_support_iff.mpr hnz')).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
    have hShift : (∑ j : Fin n, (e + Finsupp.single i 1 : Fin n →₀ ℕ) j) = (∑ j, e j) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    omega
  have hT1 : polyCutNorm (dDeg + 1) (C (Real.sqrt (2 * 1) : ℂ) * pderiv i p) ≤
      Real.sqrt 2 * cP * (Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := by
    rw [polyCutNorm_C_mul, hSq2]
    have hMono := polyCutNorm_mono_le (Nat.le_succ dDeg) hPderivDeg
    have hPd := polyCutNorm_pderiv_le dDeg i hp
    calc
      Real.sqrt 2 * polyCutNorm (dDeg + 1) (pderiv i p)
        ≤ Real.sqrt 2 * (cP * ((Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) * polyCutNorm dDeg p)) :=
          mul_le_mul_of_nonneg_left (hMono.trans (mul_le_mul_of_nonneg_left hPd (by positivity))) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * cP * (Fintype.card (CutExp n dDeg) : ℝ) * ((dDeg : ℝ) + 1) * polyCutNorm dDeg p := by ring
  have hT2 : polyCutNorm (dDeg + 1) (C (Complex.I * (Real.sqrt (2 * 1) : ℂ)⁻¹) * linearPhaseRow (H i) * p) ≤
      (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * cP * c1 ^ 2 * polyCutNorm dDeg p := by
    rw [mul_assoc, polyCutNorm_C_mul, hSq2Inv]
    have hExp : linearPhaseRow (H i) * p = ∑ j : Fin n, C (H i j) * (X j * p) := by
      unfold linearPhaseRow
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hExp]
    have hSum : polyCutNorm (dDeg + 1) (∑ j : Fin n, C (H i j) * (X j * p)) ≤
        (n : ℝ) * M_H * cP * c1 ^ 2 * polyCutNorm dDeg p := by
      calc
        polyCutNorm (dDeg + 1) (∑ j : Fin n, C (H i j) * (X j * p))
          ≤ ∑ j : Fin n, polyCutNorm (dDeg + 1) (C (H i j) * (X j * p)) := polyCutNorm_sum_le _ _ _
        _ ≤ ∑ _j : Fin n, M_H * (cP * c1 * c1 * polyCutNorm dDeg p) := Finset.sum_le_sum fun j _ => by
            rw [polyCutNorm_C_mul]
            exact mul_le_mul (hH i j) (polyCutNorm_X_mul_le dDeg j hp) (polyCutNorm_nonneg _ _) hMH
        _ = (n : ℝ) * M_H * cP * c1 ^ 2 * polyCutNorm dDeg p := by simp; ring
    calc
      (Real.sqrt 2)⁻¹ * polyCutNorm (dDeg + 1) (∑ j : Fin n, C (H i j) * (X j * p))
        ≤ (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H * cP * c1 ^ 2 * polyCutNorm dDeg p) :=
          mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (Real.sqrt_nonneg 2))
      _ = (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * cP * c1 ^ 2 * polyCutNorm dDeg p := by ring
  exact ((polyCutNorm_add_le (dDeg + 1) _ _).trans (add_le_add hT1 hT2)).trans_eq (by ring)

theorem polyCutNorm_entryTaylor_le (a : E n → ℂ) (z : E n) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ‖iteratedFDeriv ℝ k a z‖ ≤ M) :
    polyCutNorm k (entryTaylor a z k) ≤
      (Fintype.card (CutExp n k) : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) * M := by
  unfold entryTaylor
  rw [polyCutNorm_C_mul]
  have hFacNorm : ‖((k.factorial : ℂ)⁻¹)‖ = (k.factorial : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hFacNorm]
  have hSumLe : polyCutNorm k (∑ word : Fin k → Fin n,
      C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) * ∏ l, X (word l)) ≤
      (Fintype.card (CutExp n k) : ℝ) * (n : ℝ) ^ k * M := by
    have hWord (word : Fin k → Fin n) :
        polyCutNorm k (C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) *
          ∏ l, X (word l)) ≤ (Fintype.card (CutExp n k) : ℝ) * M := by
      rw [polyCutNorm_C_mul]
      have hBasisNorm (l : Fin k) : ‖EuclideanSpace.basisFun (Fin n) ℝ (word l)‖ = 1 := by
        simp [EuclideanSpace.basisFun_apply]
      have hEval : ‖iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))‖ ≤ M := by
        have hOp := (iteratedFDeriv ℝ k a z).le_opNorm (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))
        simp only [hBasisNorm, Finset.prod_const_one, mul_one] at hOp
        exact hOp.trans ha
      have hProdMon : (∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)) =
          monomial (∑ l : Fin k, Finsupp.single (word l) 1) 1 := by
        have hGen (s : Finset (Fin k)) :
            (∏ l ∈ s, (X (word l) : MvPolynomial (Fin n) ℂ)) =
              monomial (∑ l ∈ s, Finsupp.single (word l) 1) 1 := by
          induction s using Finset.induction_on with
          | empty => simp [monomial_zero']
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
              show (X (word a) : MvPolynomial (Fin n) ℂ) = monomial (Finsupp.single (word a) 1) 1 from rfl,
              monomial_mul_monomial, one_mul]
        exact hGen Finset.univ
      have hProdNorm : polyCutNorm k (∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)) ≤
          (Fintype.card (CutExp n k) : ℝ) := by
        rw [hProdMon]
        unfold polyCutNorm
        have h1 := l2_le_card_mul_sup
          (WithLp.toLp 2 (fun e : CutExp n k => (monomial (∑ l : Fin k, Finsupp.single (word l) 1) (1 : ℂ)).coeff (cutExpToFinsupp e)))
          zero_le_one fun e => by
            simp only [coeff_monomial]
            split_ifs <;> simp
        simpa only [mul_one] using h1
      calc
        ‖iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))‖ *
            polyCutNorm k (∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ))
          ≤ M * (Fintype.card (CutExp n k) : ℝ) := mul_le_mul hEval hProdNorm (polyCutNorm_nonneg _ _) hM
        _ = (Fintype.card (CutExp n k) : ℝ) * M := mul_comm _ _
    calc
      polyCutNorm k (∑ word : Fin k → Fin n,
          C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) * ∏ l, X (word l))
        ≤ ∑ word : Fin k → Fin n, polyCutNorm k
            (C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) * ∏ l, X (word l)) :=
          polyCutNorm_sum_le _ _ _
      _ ≤ ∑ _word : Fin k → Fin n, (Fintype.card (CutExp n k) : ℝ) * M := Finset.sum_le_sum fun w _ => hWord w
      _ = (Fintype.card (Fin k → Fin n) : ℝ) * ((Fintype.card (CutExp n k) : ℝ) * M) := by simp
      _ = (Fintype.card (CutExp n k) : ℝ) * (n : ℝ) ^ k * M := by
          simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; ring
  calc
    (k.factorial : ℝ)⁻¹ * polyCutNorm k (∑ word : Fin k → Fin n,
        C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) * ∏ l, X (word l))
      ≤ (k.factorial : ℝ)⁻¹ * ((Fintype.card (CutExp n k) : ℝ) * (n : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card (CutExp n k) : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) * M := by ring

end PolyCutAlgebra

/-! ## Section 2: Uniform `O(1)` Bound for `normalizedOperator b (stressOperators ...)` -/

section NormalizedStressBound

variable {n : ℕ} {κ : Type*} [Fintype κ]

private lemma polyCutNorm_scaled_matrixTaylor_le {n : ℕ} {κ : Type*}
    {S r m : ℕ} {b Cbox M_tay Mq : ℝ}
    (hb : 0 < b) (hm : m ≤ S + 2) (_hMq : 0 ≤ Mq)
    (hCardM : (Fintype.card (CutExp n m) : ℝ) ≤ Cbox)
    (hMtay : M_tay = Cbox * ((n : ℝ) + 1) ^ (S + 2))
    (M : E n → Matrix κ (Fin n) ℂ) (z : E n) (a : κ) (l : Fin n)
    (hq : b ^ (r + 1) * ‖iteratedFDeriv ℝ m (fun y => M y a l) z‖ ≤ Mq) :
    polyCutNorm m (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 M z m a l) ≤ M_tay * Mq := by
  have hCboxNN : 0 ≤ Cbox := (Nat.cast_nonneg _).trans hCardM
  unfold matrixTaylor
  have hEq : C ((b : ℂ) ^ (r + 1)) * (C ((Real.sqrt (2 * 1) : ℂ)⁻¹ ^ m) * entryTaylor (fun y => M y a l) z m) =
      C ((Real.sqrt (2 * 1) : ℂ)⁻¹ ^ m) * (C ((b : ℂ) ^ (r + 1)) * entryTaylor (fun y => M y a l) z m) := by ring
  rw [hEq, polyCutNorm_C_mul, polyCutNorm_C_mul]
  have hSqInv : ‖(Real.sqrt (2 * 1) : ℂ)⁻¹ ^ m‖ ≤ 1 := by
    rw [norm_pow, norm_inv, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hGe1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    exact pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (inv_le_one_of_one_le₀ hGe1)
  have hBnorm : ‖(b : ℂ) ^ (r + 1)‖ = b ^ (r + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]
  rw [hBnorm]
  have hEnt := polyCutNorm_entryTaylor_le (fun y => M y a l) z m (norm_nonneg _) le_rfl
  have hFacGe1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hPowLe : (n : ℝ) ^ m / (m.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (S + 2) := by
    have h1 : (n : ℝ) ^ m / (m.factorial : ℝ) ≤ (n : ℝ) ^ m := div_le_self (by positivity) hFacGe1
    have h2 : (n : ℝ) ^ m ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) m
    have h3 : ((n : ℝ) + 1) ^ m ≤ ((n : ℝ) + 1) ^ (S + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm
    exact h1.trans (h2.trans h3)
  calc
    ‖(Real.sqrt (2 * 1) : ℂ)⁻¹ ^ m‖ * (b ^ (r + 1) * polyCutNorm m (entryTaylor (fun y => M y a l) z m))
      ≤ 1 * (b ^ (r + 1) * ((Fintype.card (CutExp n m) : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) *
          ‖iteratedFDeriv ℝ m (fun y => M y a l) z‖)) :=
        mul_le_mul hSqInv (mul_le_mul_of_nonneg_left hEnt (pow_nonneg hb.le _))
          (mul_nonneg (pow_nonneg hb.le _) (polyCutNorm_nonneg _ _)) zero_le_one
    _ = ((Fintype.card (CutExp n m) : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ))) *
          (b ^ (r + 1) * ‖iteratedFDeriv ℝ m (fun y => M y a l) z‖) := by ring
    _ ≤ M_tay * Mq := by
        rw [hMtay]
        exact mul_le_mul (mul_le_mul hCardM hPowLe (by positivity) hCboxNN) hq
          (by positivity) (by positivity)

private lemma norm_iteratedFDeriv_I_mul_le {n : ℕ} (m : ℕ) (g : E n → ℂ) (z : E n)
    (hg : ContDiffAt ℝ ∞ g z) :
    ‖iteratedFDeriv ℝ m (fun y => Complex.I * g y) z‖ ≤ ‖iteratedFDeriv ℝ m g z‖ := by
  let L_I : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hLnorm : ‖L_I‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L_I zero_le_one fun w => ?_
    change ‖Complex.I * w‖ ≤ 1 * ‖w‖
    rw [norm_mul, Complex.norm_I]
  have hFun : (fun y => Complex.I * g y) = L_I ∘ g := rfl
  rw [hFun]
  exact (L_I.norm_iteratedFDeriv_comp_left hg (by simp : (m : WithTop ℕ∞) ≤ ∞)).trans
    ((mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)).trans_eq (one_mul _))

private lemma normalizedHigherStress_le {n : ℕ} {κ : Type*} [Fintype κ]
    {S r d : ℕ} (hrS : r ≤ S) (hd : d ≤ 3 * S)
    {M_H M_car M_dir M_con : ℝ} (hMH : 0 ≤ M_H) (hMcar : 0 ≤ M_car) (hMdir : 0 ≤ M_dir) (hMcon : 0 ≤ M_con)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j, ‖H i j‖ ≤ M_H)
    {z : E n} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {car con : E n → Matrix κ (Fin n) ℂ} {dir : Fin n → E n → Matrix κ (Fin n) ℂ}
    (hCarSm : ∀ a l, ContDiffAt ℝ ∞ (fun y => car y a l) z)
    (hCar : ∀ a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => car y a l) z‖ ≤ M_car)
    (hDir : ∀ i a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ j (fun y => dir i y a l) z‖ ≤ M_dir)
    (hCon : ∀ a l, ∀ j ≤ S, b ^ j * ‖iteratedFDeriv ℝ j (fun y => con y a l) z‖ ≤ M_con)
    {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : RowDegree d f)
    {Dmax : ℕ} (hDmax : Dmax = 4 * S + 3)
    {Cbox c1 M_env M_tay M_Qhi : ℝ}
    (hCardLe : ∀ dDeg ≤ Dmax, (Fintype.card (CutExp n dDeg) : ℝ) ≤ Cbox)
    (hc1 : (Fintype.card (CutExp n 1) : ℝ) ≤ c1)
    (hMenv : M_env = Real.sqrt 2 * Cbox * Cbox * ((Dmax : ℝ) + 1) +
      (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * Cbox * c1 ^ 2)
    (hMtay : M_tay = Cbox * ((n : ℝ) + 1) ^ (S + 2))
    (hMQhi : M_Qhi = Cbox ^ 2 * M_tay * M_car + (n : ℝ) * Cbox ^ 2 * M_tay * M_dir * M_env +
      Cbox ^ 3 * M_tay * M_con)
    (a : κ) :
    polyCutNorm (r + 2 + d) (((b : ℂ) ^ (r + 1)) • higherStress 1 H z car con dir r f a) ≤
      M_Qhi * ∑ l : Fin n, polyCutNorm d (f l) := by
  have hCboxNN : 0 ≤ Cbox := (Nat.cast_nonneg _).trans (hCardLe 0 (Nat.zero_le _))
  have hc1NN : 0 ≤ c1 := (Nat.cast_nonneg _).trans hc1
  have hMtayNN : 0 ≤ M_tay := by rw [hMtay]; positivity
  have hMenvNN : 0 ≤ M_env := by rw [hMenv]; positivity
  unfold higherStress
  simp only [Pi.add_apply, smul_add]
  -- Term 1: `b^(r+1) • polyApply (matrixTaylor 1 (I • car) z (r+2)) f a`
  have hTerm1 : polyCutNorm (r + 2 + d)
      (((b : ℂ) ^ (r + 1)) • polyApply (matrixTaylor 1 (fun y => Complex.I • car y) z (r + 2)) f a) ≤
      Cbox ^ 2 * M_tay * M_car * ∑ l : Fin n, polyCutNorm d (f l) := by
    rw [smul_eq_C_mul]
    simp only [polyApply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (polyCutNorm_sum_le Finset.univ (r + 2 + d) _).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    have hDegT : (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (fun y => Complex.I • car y) z (r + 2) a l).totalDegree ≤ r + 2 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact matrixTaylor_degree 1 _ z (r + 2) a l)
    have hMul := polyCutNorm_mul_le (r + 2) d hDegT (hf l)
    have hCarI : b ^ (r + 1) * ‖iteratedFDeriv ℝ (r + 2) (fun y => (Complex.I • car y) a l) z‖ ≤ M_car := by
      have hNorm := norm_iteratedFDeriv_I_mul_le (r + 2) (fun y => car y a l) z (hCarSm a l)
      exact (mul_le_mul_of_nonneg_left hNorm (pow_nonneg hb.le _)).trans (hCar a l (r + 1) (by omega))
    have hT := polyCutNorm_scaled_matrixTaylor_le (S := S) (r := r) (m := r + 2)
      hb (by omega) hMcar (hCardLe (r + 2) (by omega)) hMtay (fun y => Complex.I • car y) z a l hCarI
    have hC1 : (Fintype.card (CutExp n (r + 2 + d)) : ℝ) ≤ Cbox := hCardLe (r + 2 + d) (by omega)
    have hC2 : (Fintype.card (CutExp n (r + 2)) : ℝ) ≤ Cbox := hCardLe (r + 2) (by omega)
    calc
      polyCutNorm (r + 2 + d)
          ((C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (fun y => Complex.I • car y) z (r + 2) a l) * f l)
        ≤ (Fintype.card (CutExp n (r + 2 + d)) : ℝ) * (Fintype.card (CutExp n (r + 2)) : ℝ) *
            polyCutNorm (r + 2) (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (fun y => Complex.I • car y) z (r + 2) a l) *
            polyCutNorm d (f l) := hMul
      _ ≤ Cbox * Cbox * (M_tay * M_car) * polyCutNorm d (f l) := by
          refine mul_le_mul_of_nonneg_right ?_ (polyCutNorm_nonneg d (f l))
          exact mul_le_mul (mul_le_mul hC1 hC2 (by positivity) hCboxNN) hT (polyCutNorm_nonneg _ _) (by positivity)
      _ = Cbox ^ 2 * M_tay * M_car * polyCutNorm d (f l) := by ring
  -- Term 2: `b^(r+1) • (∑ i, polyApply (matrixTaylor 1 (dir i) z (r+1)) (fun l => envelopeRow 1 H i (f l))) a`
  have hTerm2 : polyCutNorm (r + 2 + d)
      (((b : ℂ) ^ (r + 1)) • (∑ i : Fin n, polyApply (matrixTaylor 1 (dir i) z (r + 1))
        (fun l => envelopeRow 1 H i (f l))) a) ≤
      (n : ℝ) * Cbox ^ 2 * M_tay * M_dir * M_env * ∑ l : Fin n, polyCutNorm d (f l) := by
    simp only [Finset.sum_apply, Finset.smul_sum]
    refine (polyCutNorm_sum_le Finset.univ (r + 2 + d) _).trans ?_
    have hEachI (i : Fin n) :
        polyCutNorm (r + 2 + d) (((b : ℂ) ^ (r + 1)) •
          polyApply (matrixTaylor 1 (dir i) z (r + 1)) (fun l => envelopeRow 1 H i (f l)) a) ≤
        Cbox ^ 2 * M_tay * M_dir * M_env * ∑ l : Fin n, polyCutNorm d (f l) := by
      rw [smul_eq_C_mul]
      simp only [polyApply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (polyCutNorm_sum_le Finset.univ (r + 2 + d) _).trans ?_
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_assoc]
      have hDegT : (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (dir i) z (r + 1) a l).totalDegree ≤ r + 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact matrixTaylor_degree 1 _ z (r + 1) a l)
      have hDegE : (envelopeRow 1 H i (f l)).totalDegree ≤ d + 1 := envelopeRow_degree 1 H i (hf l)
      have hArith : r + 2 + d = (r + 1) + (d + 1) := by omega
      rw [hArith]
      have hMul := polyCutNorm_mul_le (r + 1) (d + 1) hDegT hDegE
      have hT := polyCutNorm_scaled_matrixTaylor_le (S := S) (r := r) (m := r + 1)
        hb (by omega) hMdir (hCardLe (r + 1) (by omega)) hMtay (dir i) z a l (hDir i a l (r + 1) (by omega))
      have hEnvRaw := polyCutNorm_envelopeRow_le H hMH hH d i (hf l)
      have hEnv : polyCutNorm (d + 1) (envelopeRow 1 H i (f l)) ≤ M_env * polyCutNorm d (f l) := by
        have hCd1 : (Fintype.card (CutExp n (d + 1)) : ℝ) ≤ Cbox := hCardLe (d + 1) (by omega)
        have hCd : (Fintype.card (CutExp n d) : ℝ) ≤ Cbox := hCardLe d (by omega)
        have hDle : (d : ℝ) + 1 ≤ (Dmax : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (by omega : d ≤ Dmax) 1
        have hCoeffLe :
            Real.sqrt 2 * (Fintype.card (CutExp n (d + 1)) : ℝ) * (Fintype.card (CutExp n d) : ℝ) * ((d : ℝ) + 1) +
              (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * (Fintype.card (CutExp n (d + 1)) : ℝ) * (Fintype.card (CutExp n 1) : ℝ) ^ 2 ≤ M_env := by
          rw [hMenv]
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCd1 (Real.sqrt_nonneg 2)) hCd
              (by positivity) (by positivity)) hDle (by positivity) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hCd1 (by positivity))
              (pow_le_pow_left₀ (by positivity) hc1 2) (by positivity) (by positivity)
        exact hEnvRaw.trans (mul_le_mul_of_nonneg_right hCoeffLe (polyCutNorm_nonneg d (f l)))
      have hC1 : (Fintype.card (CutExp n ((r + 1) + (d + 1))) : ℝ) ≤ Cbox := hCardLe _ (by omega)
      have hC2 : (Fintype.card (CutExp n (r + 1)) : ℝ) ≤ Cbox := hCardLe (r + 1) (by omega)
      calc
        polyCutNorm ((r + 1) + (d + 1))
            ((C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (dir i) z (r + 1) a l) * envelopeRow 1 H i (f l))
          ≤ (Fintype.card (CutExp n ((r + 1) + (d + 1))) : ℝ) * (Fintype.card (CutExp n (r + 1)) : ℝ) *
              polyCutNorm (r + 1) (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 (dir i) z (r + 1) a l) *
              polyCutNorm (d + 1) (envelopeRow 1 H i (f l)) := hMul
        _ ≤ Cbox * Cbox * (M_tay * M_dir) * (M_env * polyCutNorm d (f l)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hC1 hC2 (by positivity) hCboxNN) hT
              (polyCutNorm_nonneg _ _) (by positivity)) hEnv (polyCutNorm_nonneg _ _) (by positivity)
        _ = Cbox ^ 2 * M_tay * M_dir * M_env * polyCutNorm d (f l) := by ring
    calc
      ∑ i : Fin n, polyCutNorm (r + 2 + d) _
        ≤ ∑ _i : Fin n, Cbox ^ 2 * M_tay * M_dir * M_env * ∑ l : Fin n, polyCutNorm d (f l) :=
          Finset.sum_le_sum fun i _ => hEachI i
      _ = (n : ℝ) * Cbox ^ 2 * M_tay * M_dir * M_env * ∑ l : Fin n, polyCutNorm d (f l) := by simp; ring
  -- Term 3: `b^(r+1) • polyApply (matrixTaylor 1 con z r) f a`
  have hTerm3 : polyCutNorm (r + 2 + d)
      (((b : ℂ) ^ (r + 1)) • polyApply (matrixTaylor 1 con z r) f a) ≤
      Cbox ^ 3 * M_tay * M_con * ∑ l : Fin n, polyCutNorm d (f l) := by
    rw [smul_eq_C_mul]
    simp only [polyApply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (polyCutNorm_sum_le Finset.univ (r + 2 + d) _).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    have hDegT : (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 con z r a l).totalDegree ≤ r :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact matrixTaylor_degree 1 _ z r a l)
    have hDegProd : ((C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 con z r a l) * f l).totalDegree ≤ r + d :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hDegT (hf l))
    have hMono := polyCutNorm_mono_le (by omega : r + d ≤ r + 2 + d) hDegProd
    have hMul := polyCutNorm_mul_le r d hDegT (hf l)
    have hConB : b ^ (r + 1) * ‖iteratedFDeriv ℝ r (fun y => con y a l) z‖ ≤ M_con := by
      have hStep := hCon a l r hrS
      rw [pow_succ']
      calc
        b * b ^ r * ‖iteratedFDeriv ℝ r (fun y => con y a l) z‖
          = b * (b ^ r * ‖iteratedFDeriv ℝ r (fun y => con y a l) z‖) := by ring
        _ ≤ 1 * M_con := mul_le_mul hb1 hStep (by positivity) zero_le_one
        _ = M_con := one_mul _
    have hT := polyCutNorm_scaled_matrixTaylor_le (S := S) (r := r) (m := r)
      hb (by omega) hMcon (hCardLe r (by omega)) hMtay con z a l hConB
    have hC0 : (Fintype.card (CutExp n (r + 2 + d)) : ℝ) ≤ Cbox := hCardLe (r + 2 + d) (by omega)
    have hC1 : (Fintype.card (CutExp n (r + d)) : ℝ) ≤ Cbox := hCardLe (r + d) (by omega)
    have hC2 : (Fintype.card (CutExp n r) : ℝ) ≤ Cbox := hCardLe r (by omega)
    calc
      polyCutNorm (r + 2 + d) ((C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 con z r a l) * f l)
        ≤ (Fintype.card (CutExp n (r + 2 + d)) : ℝ) *
            ((Fintype.card (CutExp n (r + d)) : ℝ) * (Fintype.card (CutExp n r) : ℝ) *
              polyCutNorm r (C ((b : ℂ) ^ (r + 1)) * matrixTaylor 1 con z r a l) * polyCutNorm d (f l)) :=
          hMono.trans (mul_le_mul_of_nonneg_left hMul (by positivity))
      _ ≤ Cbox * (Cbox * Cbox * (M_tay * M_con) * polyCutNorm d (f l)) :=
          mul_le_mul hC0 (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hC1 hC2 (by positivity) hCboxNN) hT
              (polyCutNorm_nonneg _ _) (by positivity)) (polyCutNorm_nonneg d (f l)))
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (polyCutNorm_nonneg _ _)) (polyCutNorm_nonneg _ _)) hCboxNN
      _ = Cbox ^ 3 * M_tay * M_con * polyCutNorm d (f l) := by ring
  have hTot := (polyCutNorm_add_le (r + 2 + d) _ _).trans
    (add_le_add ((polyCutNorm_add_le (r + 2 + d) _ _).trans (add_le_add hTerm1 hTerm2)) hTerm3)
  refine hTot.trans_eq ?_
  rw [hMQhi]; ring

/-- **Uniform `O(1)` Stage-A Operator Norm for `normalizedOperator b (stressOperators 1 ...)`**:
Whenever `fderiv ℝ carrier`, `direction`, and `connection` satisfy weighted derivative bounds at
width `b ≤ 1` (`0 < b ≤ 1`), EVERY operator `Q k := normalizedOperator (b : ℂ) (stressOperators 1 H z car con dir) k`
(`1 ≤ k ≤ S + 2`) has `polyCutNorm` operator norm bounded by a PURE Stage-A constant `M_Q`
(ZERO `b⁻¹` blowup!). -/
theorem exists_normalizedStress_opNorm_bound (n : ℕ) (κ : Type*) [Fintype κ]
    (S : ℕ) (M_H M_car M_dir M_con : ℝ)
    (hMH : 0 ≤ M_H) (hMcar : 0 ≤ M_car) (hMdir : 0 ≤ M_dir) (hMcon : 0 ≤ M_con) :
    ∃ M_Q : ℝ, 0 ≤ M_Q ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ), (∀ i j, ‖H i j‖ ≤ M_H) →
      ∀ (z : E n) (b : ℝ), 0 < b → b ≤ 1 →
      ∀ (car con : E n → Matrix κ (Fin n) ℂ) (dir : Fin n → E n → Matrix κ (Fin n) ℂ),
        (∀ a l, ContDiffAt ℝ ∞ (fun y => car y a l) z) →
        (∀ a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => car y a l) z‖ ≤ M_car) →
        (∀ i a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ j (fun y => dir i y a l) z‖ ≤ M_dir) →
        (∀ a l, ∀ j ≤ S, b ^ j * ‖iteratedFDeriv ℝ j (fun y => con y a l) z‖ ≤ M_con) →
        let Q := normalizedOperator (b : ℂ) (stressOperators 1 H z car con dir)
        ∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S, ∀ f : Fin n → MvPolynomial (Fin n) ℂ,
          RowDegree d f →
          RowDegree (k + d) (Q k f) ∧
          ∀ a : κ, polyCutNorm (k + d) (Q k f a) ≤ M_Q * ∑ l : Fin n, polyCutNorm d (f l) := by
  -- Assemble a simple uniform Stage-A bound covering both `k = 1` (`firstStress`) and `k = r + 2` (`higherStress r`)
  let Dmax : ℕ := 4 * S + 3
  let Cbox : ℝ := (Fintype.card (CutExp n Dmax) : ℝ) + 1
  let c1 : ℝ := (Fintype.card (CutExp n 1) : ℝ) + 1
  have hCbox : 1 ≤ Cbox := by dsimp only [Cbox]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n Dmax))]
  have hc1 : 1 ≤ c1 := by dsimp only [c1]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n 1))]
  have hCardLe (dDeg : ℕ) (hD : dDeg ≤ Dmax) : (Fintype.card (CutExp n dDeg) : ℝ) ≤ Cbox := by
    let lift : CutExp n dDeg → CutExp n Dmax := fun e =>
      ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (e.val i).isLt).trans hD)⟩,
        e.property.trans hD⟩
    have hInj : Function.Injective lift := by
      intro e₁ e₂ h; apply Subtype.ext; funext i; apply Fin.ext
      exact congrArg (fun e : CutExp n Dmax => (e.val i).val) h
    have hLe : Fintype.card (CutExp n dDeg) ≤ Fintype.card (CutExp n Dmax) := Fintype.card_le_of_injective lift hInj
    have hCast : (Fintype.card (CutExp n dDeg) : ℝ) ≤ (Fintype.card (CutExp n Dmax) : ℝ) := by exact_mod_cast hLe
    dsimp only [Cbox]; linarith
  -- Bound `firstStress` (`k = 1`) and `higherStress r` (`k = r + 2`, `r ≤ S`)
  let M_env : ℝ := Real.sqrt 2 * Cbox * Cbox * ((Dmax : ℝ) + 1) +
      (Real.sqrt 2)⁻¹ * (n : ℝ) * M_H * Cbox * c1 ^ 2
  let M_tay : ℝ := Cbox * ((n : ℝ) + 1) ^ (S + 2)
  let M_Q1 : ℝ := (n : ℝ) * ((Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 +
      Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1))
  let M_Qhi : ℝ := Cbox ^ 2 * M_tay * M_car +
      (n : ℝ) * Cbox ^ 2 * M_tay * M_dir * M_env +
      Cbox ^ 3 * M_tay * M_con
  let M_Q : ℝ := max M_Q1 M_Qhi + 1
  have hMQnn : 0 ≤ M_Q := by dsimp only [M_Q, M_Q1, M_Qhi, M_env, M_tay]; positivity
  refine ⟨M_Q, hMQnn, ?_⟩
  intro H hH z b hb hb1 car con dir hCarSm hCar hDir hCon Q k hk1 hkS d hd f hf
  have hDeg : RowDegree (k + d) (Q k f) := by
    intro a
    change (((b : ℂ) ^ (k - 1)) • stressOperators 1 H z car con dir k f a).totalDegree ≤ k + d
    rw [smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact stressOperators_degree 1 H z car con dir k hf a)
  refine ⟨hDeg, fun a => ?_⟩
  have hSumNN : 0 ≤ ∑ l : Fin n, polyCutNorm d (f l) := Finset.sum_nonneg fun l _ => polyCutNorm_nonneg d (f l)
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: `Q 1 f = firstStress 1 T A H f`
      have hQ1 : Q 1 f = firstStress 1
          (fun i a l => fderiv ℝ (fun y => car y a l) z (EuclideanSpace.basisFun (Fin n) ℝ i))
          (fun i => dir i z) H f := by
        funext a; simp [Q, normalizedOperator, stressOperators]
      rw [hQ1]
      unfold firstStress
      have hAdd1 : 1 + d = d + 1 := Nat.add_comm 1 d
      rw [hAdd1]
      have hT1 : polyCutNorm (d + 1)
          ((∑ i : Fin n, (C (Complex.I * (Real.sqrt (2 * 1) : ℂ)⁻¹) * X i) •
            polyApply (constMatrix (drift (fun i a l => fderiv ℝ (fun y => car y a l) z
              (EuclideanSpace.basisFun (Fin n) ℝ i)) (fun i => dir i z) H i)) f) a) ≤
          (n : ℝ) * ((Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2) *
            ∑ l : Fin n, polyCutNorm d (f l) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (polyCutNorm_sum_le Finset.univ (d + 1) _).trans ?_
        have hTerm (i : Fin n) :
            polyCutNorm (d + 1) (C (Complex.I * (Real.sqrt (2 * 1) : ℂ)⁻¹) * X i *
              polyApply (constMatrix (drift (fun i a l => fderiv ℝ (fun y => car y a l) z
                (EuclideanSpace.basisFun (Fin n) ℝ i)) (fun i => dir i z) H i)) f a) ≤
            (Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 *
              ∑ l : Fin n, polyCutNorm d (f l) := by
          rw [mul_assoc, polyCutNorm_C_mul]
          have hSq2Inv : ‖Complex.I * (Real.sqrt (2 * 1) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
            rw [mul_one, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          rw [hSq2Inv]
          have hDriftBound (l : Fin n) :
              ‖drift (fun i a l => fderiv ℝ (fun y => car y a l) z (EuclideanSpace.basisFun (Fin n) ℝ i))
                (fun i => dir i z) H i a l‖ ≤ M_car + (n : ℝ) * M_H * M_dir := by
            unfold drift
            simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · have hCar0 := hCar a l 0 (Nat.zero_le _)
              rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hCar0
              have hOp := (fderiv ℝ (fun y => car y a l) z).le_opNorm (EuclideanSpace.basisFun (Fin n) ℝ i)
              have hBn : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ = 1 := by simp [EuclideanSpace.basisFun_apply]
              rw [hBn, mul_one] at hOp
              exact hOp.trans hCar0
            · refine (norm_sum_le _ _).trans ?_
              calc
                ∑ t : Fin n, ‖H t i * dir t z a l‖
                  ≤ ∑ _t : Fin n, M_H * M_dir := Finset.sum_le_sum fun t _ => by
                    rw [norm_mul]
                    have hD0 := hDir t a l 0 (Nat.zero_le _)
                    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hD0
                    exact mul_le_mul (hH t i) hD0 (norm_nonneg _) hMH
                _ = (n : ℝ) * M_H * M_dir := by simp; ring
          have hPolyApply :
              X i * polyApply (constMatrix (drift (fun i a l => fderiv ℝ (fun y => car y a l) z
                (EuclideanSpace.basisFun (Fin n) ℝ i)) (fun i => dir i z) H i)) f a =
              ∑ l : Fin n, C (drift (fun i a l => fderiv ℝ (fun y => car y a l) z
                (EuclideanSpace.basisFun (Fin n) ℝ i)) (fun i => dir i z) H i a l) * (X i * f l) := by
            simp only [polyApply, constMatrix, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hPolyApply]
          have hSumIn :
              polyCutNorm (d + 1) (∑ l : Fin n, C (drift (fun i a l => fderiv ℝ (fun y => car y a l) z
                (EuclideanSpace.basisFun (Fin n) ℝ i)) (fun i => dir i z) H i a l) * (X i * f l)) ≤
              (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 * ∑ l : Fin n, polyCutNorm d (f l) := by
            refine (polyCutNorm_sum_le Finset.univ (d + 1) _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            rw [polyCutNorm_C_mul]
            have hXmul := polyCutNorm_X_mul_le d i (hf l)
            have hC1 : (Fintype.card (CutExp n (d + 1)) : ℝ) ≤ Cbox := hCardLe (d + 1) (by omega)
            have hC2 : (Fintype.card (CutExp n 1) : ℝ) ≤ c1 := by dsimp only [c1]; linarith
            have hXle : polyCutNorm (d + 1) (X i * f l) ≤ Cbox * c1 ^ 2 * polyCutNorm d (f l) := by
              calc
                polyCutNorm (d + 1) (X i * f l)
                  ≤ (Fintype.card (CutExp n (d + 1)) : ℝ) * (Fintype.card (CutExp n 1) : ℝ) *
                      (Fintype.card (CutExp n 1) : ℝ) * polyCutNorm d (f l) := hXmul
                _ ≤ Cbox * c1 * c1 * polyCutNorm d (f l) := by
                    refine mul_le_mul_of_nonneg_right ?_ (polyCutNorm_nonneg d (f l))
                    exact mul_le_mul (mul_le_mul hC1 hC2 (by positivity) (by positivity)) hC2 (by positivity) (by positivity)
                _ = Cbox * c1 ^ 2 * polyCutNorm d (f l) := by ring
            calc
              ‖drift _ _ H i a l‖ * polyCutNorm (d + 1) (X i * f l)
                ≤ (M_car + (n : ℝ) * M_H * M_dir) * (Cbox * c1 ^ 2 * polyCutNorm d (f l)) :=
                  mul_le_mul (hDriftBound l) hXle (polyCutNorm_nonneg _ _) (by positivity)
              _ = (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 * polyCutNorm d (f l) := by ring
          calc
            (Real.sqrt 2)⁻¹ * polyCutNorm (d + 1) _
              ≤ (Real.sqrt 2)⁻¹ * ((M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 * ∑ l, polyCutNorm d (f l)) :=
                mul_le_mul_of_nonneg_left hSumIn (inv_nonneg.mpr (Real.sqrt_nonneg 2))
            _ = (Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 * ∑ l, polyCutNorm d (f l) := by ring
        calc
          ∑ i : Fin n, polyCutNorm (d + 1) _
            ≤ ∑ _i : Fin n, (Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2 *
                ∑ l : Fin n, polyCutNorm d (f l) := Finset.sum_le_sum fun i _ => hTerm i
          _ = (n : ℝ) * ((Real.sqrt 2)⁻¹ * (M_car + (n : ℝ) * M_H * M_dir) * Cbox * c1 ^ 2) *
                ∑ l : Fin n, polyCutNorm d (f l) := by simp; ring
      have hT2 : polyCutNorm (d + 1)
          ((∑ i : Fin n, (C (Real.sqrt (2 * 1) : ℂ) : MvPolynomial (Fin n) ℂ) •
            polyApply (constMatrix (dir i z)) (fun l => pderiv i (f l))) a) ≤
          (n : ℝ) * (Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1)) *
            ∑ l : Fin n, polyCutNorm d (f l) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (polyCutNorm_sum_le Finset.univ (d + 1) _).trans ?_
        have hTerm (i : Fin n) :
            polyCutNorm (d + 1) (C (Real.sqrt (2 * 1) : ℂ) *
              polyApply (constMatrix (dir i z)) (fun l => pderiv i (f l)) a) ≤
            Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) * ∑ l : Fin n, polyCutNorm d (f l) := by
          rw [polyCutNorm_C_mul]
          have hSq2 : ‖(Real.sqrt (2 * 1) : ℂ)‖ = Real.sqrt 2 := by
            rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          rw [hSq2]
          simp only [polyApply, constMatrix, Matrix.mulVec, dotProduct]
          have hSumIn :
              polyCutNorm (d + 1) (∑ l : Fin n, C (dir i z a l) * pderiv i (f l)) ≤
                M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) * ∑ l : Fin n, polyCutNorm d (f l) := by
            refine (polyCutNorm_sum_le Finset.univ (d + 1) _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            rw [polyCutNorm_C_mul]
            have hD0 := hDir i a l 0 (Nat.zero_le _)
            rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hD0
            have hPdDeg : (pderiv i (f l)).totalDegree ≤ d := by
              apply Finset.sup_le; intro e he
              have hnz := mem_support_iff.mp he
              rw [coeff_pderiv] at hnz
              have hnz' : (f l).coeff (e + Finsupp.single i 1) ≠ 0 := fun h => hnz (by rw [h, zero_mul])
              have h := (le_totalDegree (mem_support_iff.mpr hnz')).trans (hf l)
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
              have hShift : (∑ j : Fin n, (e + Finsupp.single i 1 : Fin n →₀ ℕ) j) = (∑ j, e j) + 1 := by
                simp [Finset.sum_add_distrib, Finsupp.single_apply]
              omega
            have hPd := (polyCutNorm_mono_le (Nat.le_succ d) hPdDeg).trans
              (mul_le_mul_of_nonneg_left (polyCutNorm_pderiv_le d i (hf l)) (by positivity))
            have hC1 : (Fintype.card (CutExp n (d + 1)) : ℝ) ≤ Cbox := hCardLe (d + 1) (by omega)
            have hC2 : (Fintype.card (CutExp n d) : ℝ) ≤ Cbox := hCardLe d (by omega)
            have hDle : (d : ℝ) + 1 ≤ (Dmax : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (by omega : d ≤ Dmax) 1
            have hPdBox : polyCutNorm (d + 1) (pderiv i (f l)) ≤ Cbox * Cbox * ((Dmax : ℝ) + 1) * polyCutNorm d (f l) := by
              calc
                polyCutNorm (d + 1) (pderiv i (f l))
                  ≤ (Fintype.card (CutExp n (d + 1)) : ℝ) *
                      ((Fintype.card (CutExp n d) : ℝ) * ((d : ℝ) + 1) * polyCutNorm d (f l)) := hPd
                _ ≤ Cbox * (Cbox * ((Dmax : ℝ) + 1) * polyCutNorm d (f l)) :=
                    mul_le_mul hC1
                      (mul_le_mul_of_nonneg_right (mul_le_mul hC2 hDle (by positivity) (by positivity))
                        (polyCutNorm_nonneg d (f l)))
                      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (polyCutNorm_nonneg d (f l)))
                      (by positivity)
                _ = Cbox * Cbox * ((Dmax : ℝ) + 1) * polyCutNorm d (f l) := by ring
            calc
              ‖dir i z a l‖ * polyCutNorm (d + 1) (pderiv i (f l))
                ≤ M_dir * (Cbox * Cbox * ((Dmax : ℝ) + 1) * polyCutNorm d (f l)) :=
                  mul_le_mul hD0 hPdBox (polyCutNorm_nonneg _ _) hMdir
              _ = M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) * polyCutNorm d (f l) := by ring
          calc
            Real.sqrt 2 * polyCutNorm (d + 1) _
              ≤ Real.sqrt 2 * (M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) * ∑ l, polyCutNorm d (f l)) :=
                mul_le_mul_of_nonneg_left hSumIn (Real.sqrt_nonneg 2)
            _ = Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) * ∑ l, polyCutNorm d (f l) := by ring
        calc
          ∑ i : Fin n, polyCutNorm (d + 1) _
            ≤ ∑ _i : Fin n, Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1) *
                ∑ l : Fin n, polyCutNorm d (f l) := Finset.sum_le_sum fun i _ => hTerm i
          _ = (n : ℝ) * (Real.sqrt 2 * M_dir * Cbox * Cbox * ((Dmax : ℝ) + 1)) *
                ∑ l : Fin n, polyCutNorm d (f l) := by simp; ring
      have hTot := (polyCutNorm_add_le (d + 1) _ _).trans (add_le_add hT1 hT2)
      have hMle : M_Q1 ≤ M_Q := (le_max_left _ _).trans (by dsimp only [M_Q]; linarith)
      calc
        polyCutNorm (d + 1) _
          ≤ M_Q1 * ∑ l : Fin n, polyCutNorm d (f l) := by
            refine hTot.trans_eq ?_; dsimp only [M_Q1]; ring
        _ ≤ M_Q * ∑ l : Fin n, polyCutNorm d (f l) := mul_le_mul_of_nonneg_right hMle hSumNN
    | succ r =>
      -- `k = r + 2` (`r ≤ S`): `Q (r + 2) f = b^(r + 1) • higherStress 1 H z car con dir r f`
      have hrS : r ≤ S := by omega
      have hQhi : Q (r + 2) f a = ((b : ℂ) ^ (r + 1)) • higherStress 1 H z car con dir r f a := rfl
      rw [hQhi]
      have hc1Le : (Fintype.card (CutExp n 1) : ℝ) ≤ c1 := by dsimp only [c1]; linarith
      have hHi := normalizedHigherStress_le hrS hd hMH hMcar hMdir hMcon hH hb hb1 hCarSm hCar hDir hCon hf
        rfl hCardLe hc1Le rfl rfl rfl a
      have hMle : M_Qhi ≤ M_Q := (le_max_right _ _).trans (by dsimp only [M_Q]; linarith)
      exact hHi.trans (mul_le_mul_of_nonneg_right hMle hSumNN)

end NormalizedStressBound

/-! ## Section 3: Inductive `C_hist * (1 + gap⁻¹)^S` Bound for `normalizedCoefficients` -/

section NormalizedCoefficientsBound

/-- **Inductive Stage-A Bound for `normalizedCoefficients`**:
Given any operator family `Q : ℕ → Col (Fin n) (Fin n) → Col (Fin n) κ` obeying the `O(1)`
degree/norm bound `M_Q` for `1 ≤ k ≤ S + 2`, plus entry bounds `(M_R, M_L, M_B)`, `‖b‖ ≤ 1`,
`‖vecOfMat2 U‖ ≤ M_U`, `c_U ≤ λ_min(twoColumnGram U)`, and spectral floor `gap > 0` up to `3 * S + n`,
there exists a pure Stage-A constant `C_hist ≥ 1` such that EVERY entry of
`vs := normalizedCoefficients Q R L B 1 U b S` satisfies
`(vs.get t a).totalDegree ≤ 3 * S` and `polyCutNorm (3 * S) (vs.get t a) ≤ C_hist * (1 + gap⁻¹)^S`! -/
theorem exists_normalizedCoefficients_opNorm_bound (n : ℕ) (κ : Type*) [Fintype κ]
    (S : ℕ) (M_Q M_R M_L M_B M_U c_U : ℝ)
    (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B)
    (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_hist : ℝ, 1 ≤ C_hist ∧
      ∀ (Q : ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ))
        (R : Matrix (Fin n) κ ℂ) (L : Matrix (Fin 2) κ ℂ) (B : Fin n → ℂ)
        (U : Matrix (Fin n) (Fin 2) ℂ) (b : ℂ) (gap : ℝ),
        (∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S, ∀ f : Fin n → MvPolynomial (Fin n) ℂ,
          RowDegree d f →
          RowDegree (k + d) (Q k f) ∧
          ∀ a : κ, polyCutNorm (k + d) (Q k f a) ≤ M_Q * ∑ l : Fin n, polyCutNorm d (f l)) →
        (∀ a l, ‖R a l‖ ≤ M_R) →
        (∀ a l, ‖L a l‖ ≤ M_L) →
        (∀ l, ‖B l‖ ≤ M_B) →
        ‖b‖ ≤ 1 →
        ‖vecOfMat2 U‖ ≤ M_U →
        (twoColumnGram U).PosDef →
        (∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram U *ᵥ (fun j => v j)).re) →
        0 < gap →
        (∀ u ≤ 3 * S + n, ∀ v ≤ 3 * S + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)|) →
        ∀ j ≤ S,
          let vs := normalizedCoefficients Q R L B 1 U b j
          GradedCoefficients vs ∧
          ∀ t : Fin vs.length, ∀ a : Fin n,
            (vs.get t a).totalDegree ≤ 3 * S ∧
            polyCutNorm (3 * S) (vs.get t a) ≤ C_hist * (1 + gap⁻¹) ^ S := by
  classical
  -- Obtain uniform `C_pair` across all `D₀ ≤ 3 * S + 1`
  choose C_p hCpPos hCpSpec using fun D₀ : Fin (3 * S + 2) =>
    exists_transportPair_opNorm_bound n D₀.val M_U c_U hMU hcU
  obtain ⟨C_pMax, hCpMax⟩ := (Set.finite_range C_p).bddAbove
  let C_pair : ℝ := max 1 C_pMax
  have hCpairPos : 0 < C_pair := zero_lt_one.trans_le (le_max_left _ _)
  let Dmax : ℕ := 3 * S + 3
  let Cbox : ℝ := (Fintype.card (CutExp n Dmax) : ℝ) + 1
  have hCardLe (dDeg : ℕ) (hD : dDeg ≤ Dmax) : (Fintype.card (CutExp n dDeg) : ℝ) ≤ Cbox := by
    let lift : CutExp n dDeg → CutExp n Dmax := fun e =>
      ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (e.val i).isLt).trans hD)⟩,
        e.property.trans hD⟩
    have hInj : Function.Injective lift := by
      intro e₁ e₂ h; apply Subtype.ext; funext i; apply Fin.ext
      exact congrArg (fun e : CutExp n Dmax => (e.val i).val) h
    have hCast : (Fintype.card (CutExp n dDeg) : ℝ) ≤ (Fintype.card (CutExp n Dmax) : ℝ) :=
      by exact_mod_cast Fintype.card_le_of_injective lift hInj
    dsimp only [Cbox]; linarith
  -- Per-step multiplicative growth factor `G_step`
  let K_row : ℝ := ((S : ℝ) + 1) * Cbox * M_Q * (n : ℝ)
  let K_im : ℝ := (Fintype.card κ : ℝ) * M_R * K_row
  let K_g : ℝ := (Fintype.card κ : ℝ) * M_L * (Cbox * M_Q * (n : ℝ) * K_im + K_row)
  let G_step : ℝ := max 1 (Cbox * K_im + 2 * M_B * Cbox * C_pair * K_g)
  have hGstep1 : 1 ≤ G_step := le_max_left _ _
  let B₀ : ℝ := max 1 M_B
  let C_step : ℕ → ℝ := fun j => B₀ * G_step ^ j
  let C_hist : ℝ := Cbox * C_step S
  have hChist1 : 1 ≤ C_hist := by
    have hCbox1 : 1 ≤ Cbox := by dsimp only [Cbox]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n Dmax))]
    have hB01 : 1 ≤ B₀ := le_max_left _ _
    have hG1 : 1 ≤ G_step ^ S := one_le_pow₀ hGstep1
    have hCs1 : 1 ≤ C_step S := by
      dsimp only [C_step]; nlinarith
    dsimp only [C_hist]; nlinarith
  refine ⟨C_hist, hChist1, ?_⟩
  intro Q R L B U b gap hQ hR hL hB hb1 hUnorm hGram hLow hgap hFloor
  have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith [inv_pos.mpr hgap]
  -- Core induction proving degree `3 * (vs.length - 1 - t)` and exact `polyCutNorm (3 * ...)` bound `C_step j * (1 + gap⁻¹)^j`
  have hCore : ∀ j ≤ S,
      let vs := normalizedCoefficients Q R L B 1 U b j
      GradedCoefficients vs ∧
      ∀ (t : Fin vs.length),
        let deg := 3 * (vs.length - 1 - t.val)
        RowDegree deg (vs.get t) ∧
        ∀ a : Fin n, polyCutNorm deg (vs.get t a) ≤ C_step j * (1 + gap⁻¹) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨rowDegree_mono (rankOne_degree B 1) (by simp), trivial⟩, fun t => ?_⟩
      have hLen0 : (normalizedCoefficients Q R L B 1 U b 0).length = 1 :=
        normalizedCoefficients_length Q R L B 1 U b 0
      have ht0 : t.val = 0 := by have := t.isLt; omega
      have hDeg0 : 3 * ((normalizedCoefficients Q R L B 1 U b 0).length - 1 - t.val) = 0 := by omega
      rw [hDeg0]
      refine ⟨?_, fun a => ?_⟩
      · intro a
        have hEq : (normalizedCoefficients Q R L B 1 U b 0).get t a = C (B a) * 1 := by
          have hT : t = ⟨0, by simp [normalizedCoefficients]⟩ := Fin.ext ht0
          subst hT; rfl
        rw [hEq, mul_one, totalDegree_C]
      · have hEq : (normalizedCoefficients Q R L B 1 U b 0).get t a = C (B a) * 1 := by
          have hT : t = ⟨0, by simp [normalizedCoefficients]⟩ := Fin.ext ht0
          subst hT; rfl
        rw [hEq, polyCutNorm_C_mul, polyCutNorm_one, mul_one, pow_zero, mul_one]
        dsimp only [C_step]
        rw [pow_zero, mul_one]
        exact (hB a).trans (le_max_right _ _)
    | succ j ih =>
      intro hjS
      have hPrev := ih (Nat.le_of_succ_le hjS)
      let vs := normalizedCoefficients Q R L B 1 U b j
      have hLenVs : vs.length = j + 1 := normalizedCoefficients_length Q R L B 1 U b j
      let prevC : ℝ := C_step j * (1 + gap⁻¹) ^ j
      have hPrevCnn : 0 ≤ prevC := by dsimp only [prevC, C_step]; positivity
      -- Bound `coefficientRow Q s vs` for `s = 1, 2`
      have hCoeffRow (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
          let D_row := s + 3 * j
          RowDegree D_row (coefficientRow Q s vs) ∧
          ∀ a : κ, polyCutNorm D_row (coefficientRow Q s vs a) ≤ K_row * prevC := by
        -- Prove for any prefix `l` of `vs` of length `m ≤ j + 1`!
        have hList : ∀ (l : List (Fin n → MvPolynomial (Fin n) ℂ)) (s' : ℕ),
            1 ≤ s' → s' + l.length ≤ S + 3 → l.length ≤ j + 1 →
            (∀ t : Fin l.length,
              let deg := 3 * (l.length - 1 - t.val)
              RowDegree deg (l.get t) ∧ ∀ a : Fin n, polyCutNorm deg (l.get t a) ≤ prevC) →
            RowDegree (s' + 3 * (l.length - 1)) (coefficientRow Q s' l) ∧
            ∀ a : κ, polyCutNorm (s' + 3 * (l.length - 1)) (coefficientRow Q s' l a) ≤
              (l.length : ℝ) * Cbox * M_Q * (n : ℝ) * prevC := by
          intro l
          induction l with
          | nil =>
            intro s' _ _ _ _
            refine ⟨rowDegree_zero _, fun a => by simp [coefficientRow, polyCutNorm_zero]⟩
          | cons v rest ihL =>
            intro s' hs'1 hs'S hLenL hEntries
            have hv0 := hEntries ⟨0, Nat.succ_pos _⟩
            have hvDeg : RowDegree (3 * rest.length) v := by
              simpa only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.get_eq_getElem,
                List.getElem_cons_zero] using hv0.1
            have hvNorm : ∀ a : Fin n, polyCutNorm (3 * rest.length) (v a) ≤ prevC := by
              simpa only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.get_eq_getElem,
                List.getElem_cons_zero] using hv0.2
            have hQv := hQ s' hs'1 (by simp only [List.length_cons] at hs'S; omega)
              (3 * rest.length) (by simp only [List.length_cons] at hLenL; omega) v hvDeg
            have hRestEntries : ∀ t : Fin rest.length,
                RowDegree (3 * (rest.length - 1 - t.val)) (rest.get t) ∧
                ∀ a : Fin n, polyCutNorm (3 * (rest.length - 1 - t.val)) (rest.get t a) ≤ prevC := by
              intro t
              have hT := hEntries ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
              simpa only [List.length_cons, Nat.add_sub_cancel, show rest.length - (t.val + 1) = rest.length - 1 - t.val by omega,
                List.get_eq_getElem, List.getElem_cons_succ] using hT
            have hRest := ihL (s' + 1) (by omega) (by simp only [List.length_cons] at hs'S; omega)
              (by simp only [List.length_cons] at hLenL; omega) hRestEntries
            have hDegEq : (v :: rest).length - 1 = rest.length := by simp
            rw [hDegEq]
            have hRestDeg : RowDegree (s' + 3 * rest.length) (coefficientRow Q (s' + 1) rest) := by
              cases rest with
              | nil => exact rowDegree_zero _
              | cons w rest' =>
                exact rowDegree_mono hRest.1 (by simp only [List.length_cons]; omega)
            refine ⟨rowDegree_add hQv.1 hRestDeg, fun a => ?_⟩
            change polyCutNorm (s' + 3 * rest.length) (Q s' v a + coefficientRow Q (s' + 1) rest a) ≤ _
            have h1 : polyCutNorm (s' + 3 * rest.length) (Q s' v a) ≤ Cbox * M_Q * (n : ℝ) * prevC := by
              have hSum : ∑ l : Fin n, polyCutNorm (3 * rest.length) (v l) ≤ (n : ℝ) * prevC :=
                (Finset.sum_le_sum fun l _ => hvNorm l).trans (by simp)
              have hQle := (hQv.2 a).trans (mul_le_mul_of_nonneg_left hSum hMQ)
              have hC1 : 1 ≤ Cbox := by dsimp only [Cbox]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n Dmax))]
              calc
                polyCutNorm (s' + 3 * rest.length) (Q s' v a)
                  ≤ M_Q * ((n : ℝ) * prevC) := hQle
                _ ≤ Cbox * (M_Q * ((n : ℝ) * prevC)) := le_mul_of_one_le_left (by positivity) hC1
                _ = Cbox * M_Q * (n : ℝ) * prevC := by ring
            have h2 : polyCutNorm (s' + 3 * rest.length) (coefficientRow Q (s' + 1) rest a) ≤
                (rest.length : ℝ) * Cbox * M_Q * (n : ℝ) * prevC := by
              cases rest with
              | nil => simp [coefficientRow, polyCutNorm_zero]
              | cons w rest' =>
                have hRestDegLe : s' + 1 + 3 * ((w :: rest').length - 1) ≤ s' + 3 * (w :: rest').length := by
                  simp only [List.length_cons]; omega
                rw [polyCutNorm_eq_of_deg hRestDegLe (hRest.1 a)]
                exact hRest.2 a
            have hAdd := (polyCutNorm_add_le (s' + 3 * rest.length) _ _).trans (add_le_add h1 h2)
            refine hAdd.trans_eq ?_
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
        have hApp := hList vs s hs1 (by rw [hLenVs]; omega) (by rw [hLenVs]) hPrev.2
        have hSub : vs.length - 1 = j := by rw [hLenVs]; omega
        rw [hSub] at hApp
        refine ⟨hApp.1, fun a => (hApp.2 a).trans ?_⟩
        rw [hLenVs]
        have hJle : ((j + 1 : ℕ) : ℝ) ≤ (S : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (by omega : j ≤ S) 1
        dsimp only [K_row]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJle
            (by dsimp only [Cbox]; positivity)) hMQ) (Nat.cast_nonneg n)) hPrevCnn
      -- Apply `normalizedParts` at step `j + 1` (`D₀ = 3 * (j + 1) - 2 = 3 * j + 1`)
      have hRow1 := hCoeffRow 1 le_rfl (by decide)
      have hRow2 := hCoeffRow 2 (by decide) le_rfl
      let D₀ : ℕ := 3 * vs.length - 2
      have hD0eq : D₀ = 1 + 3 * j := by dsimp only [D₀]; rw [hLenVs]; omega
      let image := -polyApply (constMatrix R) (coefficientRow Q 1 vs)
      have hImgDeg : RowDegree D₀ image := by
        rw [hD0eq]
        exact rowDegree_neg (constMatrix_degree R hRow1.1)
      have hImgNorm (a : Fin n) : polyCutNorm D₀ (image a) ≤ K_im * prevC := by
        rw [hD0eq]
        change polyCutNorm (1 + 3 * j) (-(polyApply (constMatrix R) (coefficientRow Q 1 vs) a)) ≤ _
        rw [polyCutNorm_neg]
        simp only [polyApply, constMatrix, Matrix.mulVec, dotProduct]
        refine (polyCutNorm_sum_le Finset.univ (1 + 3 * j) _).trans ?_
        calc
          ∑ l : κ, polyCutNorm (1 + 3 * j) (C (R a l) * coefficientRow Q 1 vs l)
            ≤ ∑ _l : κ, M_R * (K_row * prevC) := Finset.sum_le_sum fun l _ => by
                rw [polyCutNorm_C_mul]
                exact mul_le_mul (hR a l) (hRow1.2 l) (polyCutNorm_nonneg _ _) hMR
          _ = K_im * prevC := by simp [K_im]; ring
      let g := -polyApply (constMatrix L) (b • Q 1 image + coefficientRow Q 2 vs)
      have hQ1Img := hQ 1 le_rfl (by omega) D₀ (by rw [hD0eq]; omega) image hImgDeg
      have hD0succ : 1 + D₀ = 2 + 3 * j := by rw [hD0eq]; omega
      have hgDeg : RowDegree (D₀ + 1) g := by
        have hEq : D₀ + 1 = 2 + 3 * j := by rw [hD0eq]; omega
        rw [hEq]
        refine rowDegree_neg (constMatrix_degree L (rowDegree_add ?_ hRow2.1))
        intro a
        change (b • Q 1 image a).totalDegree ≤ 2 + 3 * j
        rw [smul_eq_C_mul]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, ← hD0succ]; exact hQ1Img.1 a)
      have hgNorm (i : Fin 2) : polyCutNorm (D₀ + 1) (g i) ≤ K_g * prevC := by
        have hEq : D₀ + 1 = 2 + 3 * j := by rw [hD0eq]; omega
        rw [hEq]
        change polyCutNorm (2 + 3 * j) (-(polyApply (constMatrix L) (b • Q 1 image + coefficientRow Q 2 vs) i)) ≤ _
        rw [polyCutNorm_neg]
        simp only [polyApply, constMatrix, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply]
        refine (polyCutNorm_sum_le Finset.univ (2 + 3 * j) _).trans ?_
        have hIn (l : κ) : polyCutNorm (2 + 3 * j) (b • Q 1 image l + coefficientRow Q 2 vs l) ≤
            (Cbox * M_Q * (n : ℝ) * K_im + K_row) * prevC := by
          have hFirst : polyCutNorm (2 + 3 * j) (b • Q 1 image l) ≤
              Cbox * M_Q * (n : ℝ) * K_im * prevC := by
            rw [polyCutNorm_smul]
            have hSumImg : ∑ q : Fin n, polyCutNorm D₀ (image q) ≤ (n : ℝ) * (K_im * prevC) :=
              (Finset.sum_le_sum fun q _ => hImgNorm q).trans (by simp)
            have hQ1Le : polyCutNorm (2 + 3 * j) (Q 1 image l) ≤ Cbox * M_Q * (n : ℝ) * K_im * prevC := by
              rw [← hD0succ]
              have h1 := (hQ1Img.2 l).trans (mul_le_mul_of_nonneg_left hSumImg hMQ)
              have hC1 : 1 ≤ Cbox := by dsimp only [Cbox]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n Dmax))]
              calc
                polyCutNorm (1 + D₀) (Q 1 image l) ≤ M_Q * ((n : ℝ) * (K_im * prevC)) := h1
                _ ≤ Cbox * (M_Q * ((n : ℝ) * (K_im * prevC))) := le_mul_of_one_le_left (by positivity) hC1
                _ = Cbox * M_Q * (n : ℝ) * K_im * prevC := by ring
            calc
              ‖b‖ * polyCutNorm (2 + 3 * j) (Q 1 image l)
                ≤ 1 * (Cbox * M_Q * (n : ℝ) * K_im * prevC) :=
                  mul_le_mul hb1 hQ1Le (polyCutNorm_nonneg _ _) zero_le_one
              _ = Cbox * M_Q * (n : ℝ) * K_im * prevC := one_mul _
          exact ((polyCutNorm_add_le (2 + 3 * j) _ _).trans (add_le_add hFirst (hRow2.2 l))).trans_eq (by ring)
        calc
          ∑ l : κ, polyCutNorm (2 + 3 * j) (C (L i l) * (b • Q 1 image l + coefficientRow Q 2 vs l))
            ≤ ∑ _l : κ, M_L * ((Cbox * M_Q * (n : ℝ) * K_im + K_row) * prevC) := Finset.sum_le_sum fun l _ => by
                rw [polyCutNorm_C_mul]
                exact mul_le_mul (hL i l) (hIn l) (polyCutNorm_nonneg _ _) hML
          _ = K_g * prevC := by simp [K_g]; ring
      -- Bound `pair = transportPair D₀ 1 U (g 0) (g 1)` using `hCpSpec`!
      have hD0lt : D₀ < 3 * S + 2 := by rw [hD0eq]; omega
      let dIdx : Fin (3 * S + 2) := ⟨D₀, hD0lt⟩
      have hCpLe : C_p dIdx ≤ C_pair := (hCpMax ⟨dIdx, rfl⟩).trans (le_max_right _ _)
      have hNoPoleD0 : ∀ u ≤ D₀ + n, ∀ v ≤ D₀ + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)| := fun u hu v hv =>
        hFloor u (by rw [hD0eq] at hu; omega) v (by rw [hD0eq] at hv; omega)
      have hPairSpec := hCpSpec dIdx U hUnorm hGram hLow gap hgap hNoPoleD0 (g 0) (g 1) (hgDeg 0) (hgDeg 1)
      have hNoPoleStrict : ∀ u ≤ D₀ + Fintype.card (Fin n), ∀ v ≤ D₀ + Fintype.card (Fin n),
          ((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U) ≠ 0 := by
        intro u hu v hv
        simp only [Fintype.card_fin] at hu hv
        exact abs_pos.mp (hgap.trans_le (hNoPoleD0 u hu v hv))
      have hPairDeg := transportPair_spec D₀ 1 zero_lt_one U hGram hNoPoleStrict (g 0) (g 1) (hgDeg 0) (hgDeg 1)
      let sol := transportPair D₀ 1 U (g 0) (g 1)
      let newCol := (normalizedParts Q R L B 1 U b vs).2
      have hDnew : 3 * vs.length = D₀ + 2 := by dsimp only [D₀]; rw [hLenVs]; omega
      have hNewDeg : RowDegree (3 * vs.length) newCol := by
        rw [hDnew]
        refine rowDegree_add ?_ (rowDegree_add ?_ ?_)
        · intro a
          change (b • image a).totalDegree ≤ D₀ + 2
          rw [smul_eq_C_mul]
          exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hImgDeg a).trans (by omega))
        · exact rowDegree_mono (rankOne_degree B sol.1) hPairDeg.2.1
        · exact rowDegree_mono (rankOne_degree (fun i => conj (B i)) sol.2) (hPairDeg.1.trans (by omega))
      have hMaxG : max (polyCutNorm (D₀ + 1) (g 0)) (polyCutNorm (D₀ + 1) (g 1)) ≤ K_g * prevC :=
        max_le (hgNorm 0) (hgNorm 1)
      have hSol1 : polyCutNorm (D₀ + 2) sol.1 ≤ C_pair * (1 + gap⁻¹) * (K_g * prevC) := by
        calc
          polyCutNorm (D₀ + 2) sol.1
            ≤ C_p dIdx * (1 + gap⁻¹) * max (polyCutNorm (D₀ + 1) (g 0)) (polyCutNorm (D₀ + 1) (g 1)) := hPairSpec.2
          _ ≤ C_pair * (1 + gap⁻¹) * (K_g * prevC) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCpLe (by positivity)) hMaxG
                (le_trans (polyCutNorm_nonneg _ _) (le_max_left _ _)) (by positivity)
      have hSol2 : polyCutNorm (D₀ + 2) sol.2 ≤ C_pair * (1 + gap⁻¹) * (K_g * prevC) := by
        rw [polyCutNorm_eq_of_deg (by omega : D₀ ≤ D₀ + 2) hPairDeg.1]
        calc
          polyCutNorm D₀ sol.2
            ≤ C_p dIdx * (1 + gap⁻¹) * max (polyCutNorm (D₀ + 1) (g 0)) (polyCutNorm (D₀ + 1) (g 1)) := hPairSpec.1
          _ ≤ C_pair * (1 + gap⁻¹) * (K_g * prevC) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCpLe (by positivity)) hMaxG
                (le_trans (polyCutNorm_nonneg _ _) (le_max_left _ _)) (by positivity)
      have hNewColEq (a : Fin n) : newCol a = b • image a + (C (B a) * sol.1 + C (conj (B a)) * sol.2) := by
        dsimp only [newCol, normalizedParts, Pi.add_apply, Pi.smul_apply, rankOne]
      have hNewNorm (a : Fin n) : polyCutNorm (3 * vs.length) (newCol a) ≤ C_step (j + 1) * (1 + gap⁻¹) ^ (j + 1) := by
        rw [hDnew, hNewColEq a]
        have hCbox1 : 1 ≤ Cbox := by dsimp only [Cbox]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CutExp n Dmax))]
        have hPart1 : polyCutNorm (D₀ + 2) (b • image a) ≤ Cbox * K_im * prevC * (1 + gap⁻¹) := by
          rw [polyCutNorm_smul, polyCutNorm_eq_of_deg (by omega : D₀ ≤ D₀ + 2) (hImgDeg a)]
          have h1 : ‖b‖ * polyCutNorm D₀ (image a) ≤ K_im * prevC :=
            (mul_le_mul hb1 (hImgNorm a) (polyCutNorm_nonneg _ _) zero_le_one).trans_eq (one_mul _)
          have h2 : K_im * prevC ≤ Cbox * (K_im * prevC) := le_mul_of_one_le_left (by positivity) hCbox1
          have h3 : Cbox * (K_im * prevC) ≤ Cbox * (K_im * prevC) * (1 + gap⁻¹) :=
            le_mul_of_one_le_right (by positivity) hGap1
          linarith
        have hPart2 : polyCutNorm (D₀ + 2) (C (B a) * sol.1 + C (conj (B a)) * sol.2) ≤
            2 * M_B * Cbox * C_pair * K_g * prevC * (1 + gap⁻¹) := by
          refine (polyCutNorm_add_le (D₀ + 2) _ _).trans ?_
          rw [polyCutNorm_C_mul, polyCutNorm_C_mul, Complex.norm_conj]
          have hA1 : ‖B a‖ * polyCutNorm (D₀ + 2) sol.1 ≤ M_B * (C_pair * (1 + gap⁻¹) * (K_g * prevC)) :=
            mul_le_mul (hB a) hSol1 (polyCutNorm_nonneg _ _) hMB
          have hA2 : ‖B a‖ * polyCutNorm (D₀ + 2) sol.2 ≤ M_B * (C_pair * (1 + gap⁻¹) * (K_g * prevC)) :=
            mul_le_mul (hB a) hSol2 (polyCutNorm_nonneg _ _) hMB
          have hSum2 : ‖B a‖ * polyCutNorm (D₀ + 2) sol.1 + ‖B a‖ * polyCutNorm (D₀ + 2) sol.2 ≤
              2 * M_B * C_pair * K_g * prevC * (1 + gap⁻¹) := by linarith
          have hLift : 2 * M_B * C_pair * K_g * prevC * (1 + gap⁻¹) ≤
              Cbox * (2 * M_B * C_pair * K_g * prevC * (1 + gap⁻¹)) := le_mul_of_one_le_left (by positivity) hCbox1
          linarith
        have hTot := (polyCutNorm_add_le (D₀ + 2) _ _).trans (add_le_add hPart1 hPart2)
        have hGLe : Cbox * K_im + 2 * M_B * Cbox * C_pair * K_g ≤ G_step := le_max_right _ _
        calc
          polyCutNorm (D₀ + 2) (b • image a + (C (B a) * sol.1 + C (conj (B a)) * sol.2))
            ≤ (Cbox * K_im + 2 * M_B * Cbox * C_pair * K_g) * (prevC * (1 + gap⁻¹)) := by linarith
          _ ≤ G_step * (prevC * (1 + gap⁻¹)) := mul_le_mul_of_nonneg_right hGLe (by positivity)
          _ = C_step (j + 1) * (1 + gap⁻¹) ^ (j + 1) := by
              dsimp only [prevC, C_step]; rw [pow_succ, pow_succ]; ring
      change GradedCoefficients (newCol :: vs) ∧
        ∀ (t : Fin (newCol :: vs).length),
          RowDegree (3 * ((newCol :: vs).length - 1 - t.val)) ((newCol :: vs).get t) ∧
          ∀ a : Fin n, polyCutNorm (3 * ((newCol :: vs).length - 1 - t.val)) ((newCol :: vs).get t a) ≤
            C_step (j + 1) * (1 + gap⁻¹) ^ (j + 1)
      refine ⟨⟨hNewDeg, hPrev.1⟩, fun t => ?_⟩
      cases ht : t.val with
      | zero =>
        have hEqDeg : 3 * ((newCol :: vs).length - 1 - 0) = 3 * vs.length := by simp
        have hT0 : t = ⟨0, by simp⟩ := Fin.ext ht
        subst hT0
        simpa only [hEqDeg, List.get_eq_getElem, List.getElem_cons_zero] using And.intro hNewDeg hNewNorm
      | succ k' =>
        have hkLt : k' < vs.length := by
          have hLt := t.isLt
          rw [ht, List.length_cons] at hLt
          omega
        let t' : Fin vs.length := ⟨k', hkLt⟩
        have hOld := hPrev.2 t'
        have hEqDeg : 3 * ((newCol :: vs).length - 1 - (k' + 1)) = 3 * (vs.length - 1 - k') := by
          simp only [List.length_cons]; omega
        have hGet : (newCol :: vs).get t = vs.get t' := by
          have hT : t = ⟨k' + 1, by simp [hkLt]⟩ := Fin.ext ht
          subst hT; rfl
        rw [hEqDeg, hGet]
        refine ⟨hOld.1, fun a => (hOld.2 a).trans ?_⟩
        have hStepGrow : C_step j ≤ C_step (j + 1) := by
          dsimp only [C_step]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGstep1 (Nat.le_succ j)) (by dsimp only [B₀]; positivity)
        have hGapGrow : (1 + gap⁻¹) ^ j ≤ (1 + gap⁻¹) ^ (j + 1) := pow_le_pow_right₀ hGap1 (Nat.le_succ j)
        exact mul_le_mul hStepGrow hGapGrow (by positivity) (by dsimp only [C_step, B₀]; positivity)
  intro j hjS
  have hJ := hCore j hjS
  refine ⟨hJ.1, fun t a => ?_⟩
  have hT := hJ.2 t
  have hLenJ : (normalizedCoefficients Q R L B 1 U b j).length = j + 1 :=
    normalizedCoefficients_length Q R L B 1 U b j
  have hDegLe : 3 * ((normalizedCoefficients Q R L B 1 U b j).length - 1 - t.val) ≤ 3 * S := by omega
  refine ⟨(hT.1 a).trans hDegLe, ?_⟩
  have hMono := polyCutNorm_mono_le hDegLe (hT.1 a)
  have hCb : (Fintype.card (CutExp n (3 * S)) : ℝ) ≤ Cbox := hCardLe (3 * S) (by dsimp only [Dmax]; omega)
  have hPowG : G_step ^ j ≤ G_step ^ S := pow_le_pow_right₀ hGstep1 hjS
  have hPowGap : (1 + gap⁻¹) ^ j ≤ (1 + gap⁻¹) ^ S := pow_le_pow_right₀ hGap1 hjS
  have hStepLe : C_step j ≤ C_step S := mul_le_mul_of_nonneg_left hPowG (by dsimp only [B₀]; positivity)
  calc
    polyCutNorm (3 * S) ((normalizedCoefficients Q R L B 1 U b j).get t a)
      ≤ (Fintype.card (CutExp n (3 * S)) : ℝ) *
          polyCutNorm (3 * ((normalizedCoefficients Q R L B 1 U b j).length - 1 - t.val))
            ((normalizedCoefficients Q R L B 1 U b j).get t a) := hMono
    _ ≤ Cbox * (C_step j * (1 + gap⁻¹) ^ j) :=
        mul_le_mul hCb (hT.2 a) (polyCutNorm_nonneg _ _) (by dsimp only [Cbox]; positivity)
    _ ≤ Cbox * (C_step S * (1 + gap⁻¹) ^ S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hStepLe hPowGap (by positivity) (by dsimp only [C_step, B₀]; positivity))
          (by dsimp only [Cbox]; positivity)
    _ = C_hist * (1 + gap⁻¹) ^ S := by dsimp only [C_hist]; ring

/-- **End-to-End Stage-A Bound for `normalizeHistory (b : ℂ) (transportCoefficients P M L B 1 U S R)`**:
Combines `exists_normalizedStress_opNorm_bound`, `exists_normalizedCoefficients_opNorm_bound`, and
`normalizedCoefficients_eq_raw` to deliver an explicit pure Stage-A constant `C_hist ≥ 1` bounding
every entry of the normalized transport history by `C_hist * (1 + gap⁻¹)^S`, ready to feed directly
as `M_fs` into `universal_nativeTaylor_lowered_price` and `universal_cut_stress_and_column_price`! -/
theorem exists_normalizeHistory_transportCoefficients_bound (n : ℕ) (κ : Type*) [Fintype κ]
    (S : ℕ) (M_H M_car M_dir M_con M_R M_L M_B M_U c_U : ℝ)
    (hMH : 0 ≤ M_H) (hMcar : 0 ≤ M_car) (hMdir : 0 ≤ M_dir) (hMcon : 0 ≤ M_con)
    (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B) (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_hist : ℝ, 1 ≤ C_hist ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ), (∀ i j, ‖H i j‖ ≤ M_H) →
      ∀ (z : E n) (b : ℝ), 0 < b → b ≤ 1 →
      ∀ (car con : E n → Matrix κ (Fin n) ℂ) (dir : Fin n → E n → Matrix κ (Fin n) ℂ),
        (∀ a l, ContDiffAt ℝ ∞ (fun y => car y a l) z) →
        (∀ a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => car y a l) z‖ ≤ M_car) →
        (∀ i a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ j (fun y => dir i y a l) z‖ ≤ M_dir) →
        (∀ a l, ∀ j ≤ S, b ^ j * ‖iteratedFDeriv ℝ j (fun y => con y a l) z‖ ≤ M_con) →
      ∀ (M : Matrix κ (Fin n) ℂ) (R : Matrix (Fin n) κ ℂ) (L : Matrix (Fin 2) κ ℂ)
        (B : Fin n → ℂ) (U : Matrix (Fin n) (Fin 2) ℂ) (gap : ℝ),
        (∀ a l, ‖R a l‖ ≤ M_R) →
        (∀ a l, ‖L a l‖ ≤ M_L) →
        (∀ l, ‖B l‖ ≤ M_B) →
        ‖vecOfMat2 U‖ ≤ M_U →
        (twoColumnGram U).PosDef →
        (∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram U *ᵥ (fun j => v j)).re) →
        0 < gap →
        (∀ u ≤ 3 * S + n, ∀ v ≤ 3 * S + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)|) →
        let P := stressOperators 1 H z car con dir
        let vs := transportCoefficients P M L B 1 U S R
        let normH := normalizeHistory (b : ℂ) vs
        normH.length = S + 1 ∧
        ∀ t : Fin normH.length, ∀ a : Fin n,
          (normH.get t a).totalDegree ≤ 3 * S ∧
          polyCutNorm (3 * S) (normH.get t a) ≤ C_hist * (1 + gap⁻¹) ^ S := by
  obtain ⟨M_Q, hMQ, hStress⟩ := exists_normalizedStress_opNorm_bound n κ S M_H M_car M_dir M_con
    hMH hMcar hMdir hMcon
  obtain ⟨C_hist, hChist1, hCoeffs⟩ := exists_normalizedCoefficients_opNorm_bound n κ S
    M_Q M_R M_L M_B M_U c_U hMQ hMR hML hMB hMU hcU
  refine ⟨C_hist, hChist1, ?_⟩
  intro H hH z b hb hb1 car con dir hCarSm hCar hDir hCon M R L B U gap
    hR hL hB hUnorm hGram hLow hgap hFloor P vs normH
  have hPolyApply (M₀ : Matrix κ (Fin n) (MvPolynomial (Fin n) ℂ)) (a : ℂ)
      (f : Fin n → MvPolynomial (Fin n) ℂ) :
      polyApply M₀ (a • f) = a • polyApply M₀ f := by
    funext r
    simp only [polyApply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hScale : ∀ (k : ℕ) (a : ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ), P k (a • f) = a • P k f := by
    intro k a f
    cases k with
    | zero => exact hPolyApply _ a f
    | succ k' =>
      cases k' with
      | zero =>
        have hPd (i : Fin n) : (fun j => pderiv i ((a • f) j)) = a • (fun j => pderiv i (f j)) := by
          funext j
          simp only [Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul]
        dsimp only [P, stressOperators, firstStress]
        simp_rw [hPd, hPolyApply]
        funext r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, smul_eq_mul,
          Finset.mul_sum, mul_add]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      | succ r =>
        have hEnv (i : Fin n) :
            (fun j => envelopeRow 1 H i ((a • f) j)) = a • (fun j => envelopeRow 1 H i (f j)) := by
          funext j
          simp only [envelopeRow, Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul]
          ring
        dsimp only [P, stressOperators, higherStress]
        simp_rw [hEnv, hPolyApply]
        rw [← Finset.smul_sum, ← smul_add, ← smul_add]
  have hEqRaw : normalizedCoefficients (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) S = normH :=
    normalizedCoefficients_eq_raw P hScale R M L B 1 U (b : ℂ) S
  have hBnorm : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb.le]; exact hb1
  have hPaid := hCoeffs (normalizedOperator (b : ℂ) P) R L B U (b : ℂ) gap
    (hStress H hH z b hb hb1 car con dir hCarSm hCar hDir hCon)
    hR hL hB hBnorm hUnorm hGram hLow hgap hFloor S le_rfl
  refine ⟨by simp [normH, vs], ?_⟩
  intro t a
  have hListGet : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Fin l₁.length),
      l₁.get i = l₂.get (Fin.cast (congrArg List.length h) i) := by
    intro _ _ _ h i; subst h; rfl
  let t' : Fin (normalizedCoefficients (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) S).length :=
    Fin.cast (congrArg List.length hEqRaw.symm) t
  have hGet : normH.get t =
      (normalizedCoefficients (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) S).get t' :=
    hListGet hEqRaw.symm t
  rw [hGet]
  exact hPaid.2 t' a

end NormalizedCoefficientsBound

#print axioms polyCutNorm_eq_of_deg
#print axioms polyCutNorm_mul_le
#print axioms polyCutNorm_pderiv_le
#print axioms polyCutNorm_envelopeRow_le
#print axioms polyCutNorm_entryTaylor_le
#print axioms exists_normalizedStress_opNorm_bound
#print axioms exists_normalizedCoefficients_opNorm_bound
#print axioms exists_normalizeHistory_transportCoefficients_bound

end CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds

