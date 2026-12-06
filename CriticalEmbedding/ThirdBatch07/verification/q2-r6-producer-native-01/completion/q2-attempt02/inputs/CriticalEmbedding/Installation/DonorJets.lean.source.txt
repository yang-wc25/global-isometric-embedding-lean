import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.NormalStrain
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Finite-order charge of the old donor row

All derivatives are taken on the open chart where the donor is normal to the
actual old map. The inputs are bounds for the signed coefficient and the old
projected row discrepancy on the same native window and scale. The physical
metric remainder is computed after summing the donor positions.
-/

noncomputable section

open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NormalStrain

namespace CriticalEmbedding.Installation.DonorJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two native weights split at each term of Leibniz's formula. -/
theorem weighted_product_at (J : ℕ) (r : {t : ℝ // 0 < t}) (O S : Set X)
    (hO : IsOpen O) (hSO : S ⊆ O) (a b : X → ℝ) (A B : ℝ)
    (ha : ContDiffOn ℝ J a O) (hb : ContDiffOn ℝ J b O)
    (hA : WeightedJetBound J r S a A) (hB : WeightedJetBound J r S b B)
    (j : ℕ) (hj : j ≤ J) (x : X) (hx : x ∈ S) :
    (r : ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => a y * b y) x‖ ≤ 2^j * A * B := by
  have hr := r.property.le
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := norm_iteratedFDerivWithin_mul_le ha hb hO.uniqueDiffOn (hSO hx) hj'
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO (hSO hx)] at h
  calc
    _ ≤ (r : ℝ)^j * ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (j-i) b x‖ :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hr _)
    _ = _ := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have hp : (r : ℝ)^j = (r : ℝ)^i * (r : ℝ)^(j-i) := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      rw [hp]
      calc
        _ = (j.choose i : ℝ) * ((r : ℝ)^i * ‖iteratedFDeriv ℝ i a x‖) *
            ((r : ℝ)^(j-i) * ‖iteratedFDeriv ℝ (j-i) b x‖) := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (hA.2 i (hij.trans hj) x hx) (by positivity))
          (hB.2 (j-i) ((Nat.sub_le _ _).trans hj) x hx)
          (mul_nonneg (pow_nonneg hr _) (norm_nonneg _)) (mul_nonneg (by positivity) hA.1)
    _ = 2^j * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The true normal displacement of a signed donor. -/
def position (U : D → V) (a : D → ℝ) (μ C : ℝ) (y : D) : V :=
  (μ / (2*C) * a y) • U y

/-- The actual old shape on the two chart vectors, less its strong-donor model. -/
def rowError (F U : D → V) (φ : D → ℝ) (μ C : ℝ) (v w y : D) : ℝ :=
  inner ℝ ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) y v w)) (U y) -
      μ*C * (fderiv ℝ φ y v * fderiv ℝ φ y w)

/-- The projected row has the required regularity from the derivatives of
the old map, phase, and normal column. Only the contracted Hessian is needed,
so the rank of the old differential need not be locally constant. -/
theorem rowError_contDiffOn (J : ℕ) (F U : D → V) (φ : D → ℝ) (μ C : ℝ)
    (v w : D) (O : Set D) (hO : IsOpen O) (hF : ContDiffOn ℝ (J + 2 : ℕ) F O)
    (hU : ContDiffOn ℝ J U O) (hφ : ContDiffOn ℝ (J + 1 : ℕ) φ O)
    (hn : ∀ x ∈ O, U x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ) :
    ContDiffOn ℝ J (rowError F U φ μ C v w) O := by
  have hdF : ContDiffOn ℝ (J + 1 : ℕ) (fderiv ℝ F) O :=
    hF.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hddF : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ F)) O :=
    hdF.fderiv_of_isOpen hO (by simp)
  have hdφ : ContDiffOn ℝ J (fderiv ℝ φ) O := hφ.fderiv_of_isOpen hO (by simp)
  have hh : ContDiffOn ℝ J (fun y => fderiv ℝ (fderiv ℝ F) y v w) O :=
    (hddF.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hm : ContDiffOn ℝ J (fun y => μ*C * (fderiv ℝ φ y v * fderiv ℝ φ y w)) O :=
    contDiffOn_const.mul ((hdφ.clm_apply contDiffOn_const).mul (hdφ.clm_apply contDiffOn_const))
  apply ((hh.inner ℝ hU).sub hm).congr
  intro x hx
  have hp := Submodule.starProjection_inner_eq_zero (fderiv ℝ (fderiv ℝ F) x v w) (U x) (hn x hx)
  rw [inner_sub_left, sub_eq_zero] at hp
  exact congrArg (fun t => t - _) hp.symm

/-- The discrepancy seen by a normalized old row, with the division on the
actual projected Hessian before subtracting the modeled row. -/
def dividedRowError (F U : D → V) (φ : D → ℝ) (μ C : ℝ) (v w y : D) : ℝ :=
  inner ℝ ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) y v w)) (U y) / μ -
      C * (fderiv ℝ φ y v * fderiv ℝ φ y w)

/-- A finite jet allowance already proved for the divided prior row is
converted back into native units at every order, including zero. -/
theorem rowError_weighted_of_divided (J : ℕ) (F U : D → V) (φ : D → ℝ) (μ C : ℝ)
    (hμ : 0 < μ) (v w : D) (r : {t : ℝ // 0 < t}) (O S : Set D) (hO : IsOpen O)
    (hSO : S ⊆ O) (hF : ContDiffOn ℝ (J + 2 : ℕ) F O) (hU : ContDiffOn ℝ J U O)
    (hφ : ContDiffOn ℝ (J + 1 : ℕ) φ O)
    (hn : ∀ x ∈ O, U x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (B : ℝ) (hB : WeightedJetBound J r S (dividedRowError F U φ μ C v w) B) :
    WeightedJetBound J r S (rowError F U φ μ C v w) (μ * B) := by
  let raw := rowError F U φ μ C v w
  let normalized := dividedRowError F U φ μ C v w
  have hs : ContDiffOn ℝ J raw O := rowError_contDiffOn J F U φ μ C v w O hO hF hU hφ hn
  have hd : normalized = μ⁻¹ • raw := by
    funext y
    simp only [normalized, raw, rowError, dividedRowError, Pi.smul_apply, smul_eq_mul]
    field_simp
  have heq : raw = μ • normalized := by rw [hd, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hds : ContDiffOn ℝ J normalized O := by
    rw [hd]
    exact hs.const_smul μ⁻¹
  refine ⟨mul_nonneg hμ.le hB.1, ?_⟩
  intro j hj x hx
  change (r : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ μ * B
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [heq, iteratedFDeriv_const_smul_apply ((hds.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'),
    norm_smul, Real.norm_of_nonneg hμ.le]
  calc
    _ = μ * ((r : ℝ)^j * ‖iteratedFDeriv ℝ j normalized x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB.2 j hj x hx) hμ.le

/-- On a single donor the exact residual uses the same normal and phase at x. -/
theorem single_charge_eq (F U : D → V) (a φ : D → ℝ) (μ C : ℝ) (hC : C ≠ 0)
    (x v w : D) (hF : ContDiffAt ℝ 2 F x) (hU : DifferentiableAt ℝ U x)
    (ha : DifferentiableAt ℝ a x)
    (hn : ∀ᶠ y in 𝓝 x, U y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + position U a μ C) x v w - coordinateGram F x v w +
      μ^2 * a x * (fderiv ℝ φ x v * fderiv ℝ φ x w) -
      coordinateGram (position U a μ C) x v w =
      -(μ/C) * (a x * rowError F U φ μ C v w x) := by
  have h := donor_increment_with_row_error F U a (fderiv ℝ φ x) μ C hC x v w hF hU ha hn
  dsimp only at h
  change coordinateGram (F + position U a μ C) x v w - coordinateGram F x v w = _ at h
  rw [h]
  unfold position rowError
  ring

variable {ι : Type*}

/-- The superposed metric discrepancy after adding back its modeled debit
and subtracting all ordered quadratic Gram terms. -/
def physicalCharge (s : Finset ι) (F : D → V) (U : ι → D → V) (a φ : ι → D → ℝ)
    (μ C : ℝ) (v w x : D) : ℝ :=
  let Z := fun i => position (U i) (a i) μ C
  coordinateGram (F + fun y => ∑ i ∈ s, Z i y) x v w - coordinateGram F x v w +
    (∑ i ∈ s, μ^2 * a i x * (fderiv ℝ (φ i) x v * fderiv ℝ (φ i) x w)) -
    ∑ i ∈ s, ∑ l ∈ s, inner ℝ (fderiv ℝ (Z i) x v) (fderiv ℝ (Z l) x w)

/-- The full physical charge is a sum of the individual old-row errors.
The identity holds on every point of the donor buffer. -/
theorem physicalCharge_eq (s : Finset ι) (F : D → V) (U : ι → D → V) (a φ : ι → D → ℝ)
    (μ C : ℝ) (hC : C ≠ 0) (x v w : D) (hF : ContDiffAt ℝ 2 F x)
    (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x) (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, U i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    physicalCharge s F U a φ μ C v w x =
      ∑ i ∈ s, (-(μ/C)) * (a i x * rowError F (U i) (φ i) μ C v w x) := by
  let Z := fun i => position (U i) (a i) μ C
  have hd i (hi : i ∈ s) : DifferentiableAt ℝ (Z i) x :=
    ((ha i hi).const_mul _).smul (hU i hi)
  have hnZ : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, Z i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy i hi
    exact Submodule.smul_mem _ _ (hy i hi)
  have h := metric_increment_finite_normal_sum s F Z x v w hF hd hnZ
  unfold physicalCharge
  dsimp only
  change coordinateGram (F + fun y => ∑ i ∈ s, Z i y) x v w - coordinateGram F x v w + _ - _ = _
  let b := fun i => inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) x v w)) (Z i x)
  let m := fun i => μ^2 * a i x * (fderiv ℝ (φ i) x v * fderiv ℝ (φ i) x w)
  let q := ∑ i ∈ s, ∑ l ∈ s, inner ℝ (fderiv ℝ (Z i) x v) (fderiv ℝ (Z l) x w)
  rw [h]
  change -(2 * ∑ i ∈ s, b i) + q + (∑ i ∈ s, m i) - q = _
  calc
    _ = ∑ i ∈ s, (-2 * b i + m i) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, Z, position, real_inner_smul_right, m, rowError]
      field_simp
      ring

/-- Finite native jet bound for the actual charged metric. The independent
coefficient and row allowances may vary by donor. No derivatives of the final
physical charge occur in the assumptions. -/
theorem physicalCharge_weightedJets (s : Finset ι) (F : D → V) (U : ι → D → V)
    (a φ : ι → D → ℝ) (μ C e : ℝ) (hμ : 0 ≤ μ) (hC : 0 < C) (he : 0 ≤ e)
    (v w : D) (J : ℕ) (r : {t : ℝ // 0 < t}) (O S : Set D) (hO : IsOpen O)
    (hSO : S ⊆ O) (hF : ContDiffOn ℝ (J + 2 : ℕ) F O)
    (hU : ∀ i ∈ s, DifferentiableOn ℝ (U i) O)
    (ha : ∀ i ∈ s, DifferentiableOn ℝ (a i) O)
    (hn : ∀ x ∈ O, ∀ i ∈ s, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (A B : ι → ℝ) (hB : ∀ i ∈ s, 0 ≤ B i)
    (has : ∀ i ∈ s, ContDiffOn ℝ J (a i) O)
    (hus : ∀ i ∈ s, ContDiffOn ℝ J (U i) O)
    (hφs : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (φ i) O)
    (hAJ : ∀ i ∈ s, WeightedJetBound J r S (a i) (A i))
    (hRJ : ∀ i ∈ s, WeightedJetBound J r S (rowError F (U i) (φ i) μ C v w) (μ * B i * e)) :
    WeightedJetBound J r S (physicalCharge s F U a φ μ C v w)
      (2^J * μ^2 * (∑ i ∈ s, A i * B i) * e / C) := by
  have hF2 : ContDiffOn ℝ 2 F O := hF.of_le (by exact_mod_cast (show 2 ≤ J + 2 by omega))
  have hrs i (hi : i ∈ s) := rowError_contDiffOn J F (U i) (φ i) μ C v w O hO hF
    (hus i hi) (hφs i hi) (fun x hx => hn x hx i hi)
  have hsum : 0 ≤ ∑ i ∈ s, A i * B i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hAJ i hi).1 (hB i hi)
  refine ⟨by positivity, ?_⟩
  intro j hj x hx
  have hxO := hSO hx
  have hxN := hO.mem_nhds hxO
  let err := fun i => rowError F (U i) (φ i) μ C v w
  let p := fun i y => a i y * err i y
  let z := fun i => (-(μ/C)) • p i
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hps i (hi : i ∈ s) : ContDiffAt ℝ j (p i) x :=
    ((((has i hi).mul (hrs i hi)).contDiffAt hxN).of_le hj')
  have hzs i (hi : i ∈ s) : ContDiffAt ℝ j (z i) x :=
    (hps i hi).const_smul (-(μ/C))
  have hnear : physicalCharge s F U a φ μ C v w =ᶠ[𝓝 x] fun y => ∑ i ∈ s, z i y := by
    filter_upwards [hxN] with y hy
    have hyN := hO.mem_nhds hy
    exact physicalCharge_eq s F U a φ μ C hC.ne' y v w (hF2.contDiffAt hyN)
      (fun i hi => (hU i hi).differentiableAt hyN) (fun i hi => (ha i hi).differentiableAt hyN)
      (Filter.eventually_of_mem hyN hn)
  rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_sum_apply hzs]
  have hr := r.property.le
  calc
    _ ≤ (r : ℝ)^j * ∑ i ∈ s, ‖iteratedFDeriv ℝ j (z i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hr _)
    _ = _ := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ s, 2^J * μ^2 * (A i * B i) * e / C := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := weighted_product_at J r O S hO hSO (a i) (err i) (A i) (μ * B i * e)
        (has i hi) (hrs i hi) (hAJ i hi) (hRJ i hi) j hj x hx
      change _ * ‖iteratedFDeriv ℝ j ((-(μ/C)) • p i) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hps i hi), norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (div_nonneg hμ hC.le)]
      calc
        _ = (μ/C) * ((r : ℝ)^j * ‖iteratedFDeriv ℝ j (p i) x‖) := by ring
        _ ≤ (μ/C) * (2^j * A i * (μ * B i * e)) :=
          mul_le_mul_of_nonneg_left hp (div_nonneg hμ hC.le)
        _ ≤ (μ/C) * (2^J * A i * (μ * B i * e)) := by
          gcongr
          · exact (hRJ i hi).1
          · exact (hAJ i hi).1
          · norm_num
        _ = _ := by ring
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

end CriticalEmbedding.Installation.DonorJets
