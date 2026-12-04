import CriticalEmbedding.Installation.DonorGramJets

/-! # The remaining quadratic Gram terms of a terminal tangent position

In terminal native coordinates the accumulated main and strong position is
mu times P and the tangent position is mu squared times W. Both ordered
cross terms and the entire tangent self-pairing are taken from their actual
spatial differentials. The input bounds concern the profiles on an open
chart, before applying either power of mu.
-/

noncomputable section

open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NormalStrain

namespace CriticalEmbedding.Installation.TangentGramJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The first profile supplies the adjoint slot; the second supplies the
other slot. There is no symmetry assumption on this operator. -/
def orderedGram (P W : D → V) (x : D) : D →L[ℝ] D :=
  (fderiv ℝ P x).adjoint.comp (fderiv ℝ W x)

/-- The Gram difference of the two actual positions, divided by the base
defect scale squared. -/
def dividedChange (P W : D → V) (μ : ℝ) (x : D) : D →L[ℝ] D :=
  (μ^2)⁻¹ • (gramOperator (μ • P + μ^2 • W) x - gramOperator (μ • P) x)

/-- Pairing with native tangent vectors gives the geometric difference. -/
theorem dividedChange_pair (P W : D → V) (μ : ℝ) (x v w : D) :
    inner ℝ v (dividedChange P W μ x w) =
      (coordinateGram (μ • P + μ^2 • W) x v w - coordinateGram (μ • P) x v w) / μ^2 := by
  simp only [dividedChange, smul_apply, sub_apply,
    real_inner_smul_right, inner_sub_right, gramOperator_pair, div_eq_mul_inv, mul_comm]

/-- The actual difference retains both mixed products in the order of their
inputs, followed by the tangent self-product. -/
theorem dividedChange_eq (P W : D → V) {μ : ℝ} (hμ : μ ≠ 0) (x : D)
    (hP : DifferentiableAt ℝ P x) (hW : DifferentiableAt ℝ W x) :
    dividedChange P W μ x = μ • (orderedGram P W x + orderedGram W P x) +
      μ^2 • orderedGram W W x := by
  have hp : DifferentiableAt ℝ (μ • P) x := hP.const_smul μ
  have hw : DifferentiableAt ℝ (μ^2 • W) x := hW.const_smul (μ^2)
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro v
  simp only [dividedChange, gramOperator, orderedGram, fderiv_add hp hw,
    fderiv_const_smul hP, fderiv_const_smul hW, smul_apply,
    sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, real_inner_smul_right, inner_sub_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_smul_left, inner_add_left]
  field_simp
  ring

/-- One lost derivative forms both true velocity slots, and the material
derivatives then obey the bilinear Leibniz estimate on the given buffer. -/
theorem orderedGram_native_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (P W : D → V) (A B : ℝ) (hP : ContDiffOn ℝ (J+1 : ℕ) P O)
    (hW : ContDiffOn ℝ (J+1 : ℕ) W O)
    (hA : WeightedJetBound (J+1) nativeScale S P A)
    (hB : WeightedJetBound (J+1) nativeScale S W B) :
    ContDiffOn ℝ J (orderedGram P W) O ∧
      WeightedJetBound J nativeScale S (orderedGram P W) (2^J*A*B) := by
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  let p := fderiv ℝ P
  let w := fderiv ℝ W
  let ap := adj ∘ p
  have hsP : ContDiffOn ℝ J p O := hP.fderiv_of_isOpen hO (by simp)
  have hsp : ContDiffOn ℝ J ap O := adj.contDiff.comp_contDiffOn hsP
  have hsw : ContDiffOn ℝ J w O := hW.fderiv_of_isOpen hO (by simp)
  refine ⟨hsp.clm_comp hsw, mul_nonneg (mul_nonneg (by positivity) hA.1) hB.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := (ContinuousLinearMap.compL ℝ D V D).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hsp hsw hO.uniqueDiffOn (hSO hx) hj' (ContinuousLinearMap.norm_compL_le ℝ D V D)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO (hSO hx)] at h
  simp only [one_pow, one_mul]
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have ha : ‖iteratedFDeriv ℝ i ap x‖ ≤ A := by
        rw [show ‖iteratedFDeriv ℝ i ap x‖ = ‖iteratedFDeriv ℝ i p x‖ from
          adj.norm_iteratedFDeriv_comp_left p x i, show p = fderiv ℝ P from rfl,
          norm_iteratedFDeriv_fderiv]
        simpa [nativeScale] using hA.2 (i+1) (by omega) x hx
      have hb : ‖iteratedFDeriv ℝ (j-i) w x‖ ≤ B := by
        rw [show w = fderiv ℝ W from rfl, norm_iteratedFDeriv_fderiv]
        simpa [nativeScale] using hB.2 (j-i+1) (by omega) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
        (norm_nonneg _) (mul_nonneg (by positivity) hA.1)
    _ = 2^j*A*B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA.1) hB.1

/-- The whole native Gram operator has C^J cost O(mu) after division by
mu squared. The numerical coefficient is independent of the defect scale. -/
theorem dividedChange_native_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (P W : D → V) (A B μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hP : ContDiffOn ℝ (J+1 : ℕ) P O) (hW : ContDiffOn ℝ (J+1 : ℕ) W O)
    (hA : WeightedJetBound (J+1) nativeScale S P A)
    (hB : WeightedJetBound (J+1) nativeScale S W B) :
    WeightedJetBound J nativeScale S (dividedChange P W μ) (μ * (2^J * (2*A*B + B^2))) := by
  obtain ⟨hs₁,hb₁⟩ := orderedGram_native_jets J O S hO hSO P W A B hP hW hA hB
  obtain ⟨hs₂,hb₂⟩ := orderedGram_native_jets J O S hO hSO W P B A hW hP hB hA
  obtain ⟨hs₃,hb₃⟩ := orderedGram_native_jets J O S hO hSO W W B B hW hW hB hB
  have hA0 := hA.1
  have hB0 := hB.1
  refine ⟨by positivity, ?_⟩
  intro j hj x hx
  have nx := hO.mem_nhds (hSO hx)
  let f := orderedGram P W
  let g := orderedGram W P
  let q := orderedGram W W
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hf : ContDiffAt ℝ j f x := (hs₁.contDiffAt nx).of_le hj'
  have hg : ContDiffAt ℝ j g x := (hs₂.contDiffAt nx).of_le hj'
  have hq : ContDiffAt ℝ j q x := (hs₃.contDiffAt nx).of_le hj'
  have hfg : ContDiffAt ℝ j (f+g) x := hf.add hg
  have hs : ContDiffAt ℝ j (μ • (f+g)) x := hfg.const_smul μ
  have ht : ContDiffAt ℝ j (μ^2 • q) x := hq.const_smul (μ^2)
  have he : dividedChange P W μ =ᶠ[𝓝 x] μ • (f+g) + μ^2 • q := by
    filter_upwards [nx] with y hy
    exact dividedChange_eq P W hμ.ne' y
      ((hP.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
      ((hW.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_add_apply hs ht,
    iteratedFDeriv_const_smul_apply hfg, iteratedFDeriv_const_smul_apply hq,
    iteratedFDeriv_add_apply hf hg]
  simp only [one_pow, one_mul]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg (sq_nonneg μ)]
  have h₁ : ‖iteratedFDeriv ℝ j f x‖ ≤ 2^J*A*B := by simpa [nativeScale, f] using hb₁.2 j hj x hx
  have h₂ : ‖iteratedFDeriv ℝ j g x‖ ≤ 2^J*B*A := by simpa [nativeScale, g] using hb₂.2 j hj x hx
  have h₃ : ‖iteratedFDeriv ℝ j q x‖ ≤ 2^J*B*B := by simpa [nativeScale, q] using hb₃.2 j hj x hx
  calc
    _ ≤ μ * (2^J*A*B + 2^J*B*A) + μ^2 * (2^J*B*B) := add_le_add
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hμ.le)
      (mul_le_mul_of_nonneg_left h₃ (sq_nonneg μ))
    _ ≤ μ * (2^J*A*B + 2^J*B*A) + μ * (2^J*B*B) := by
      have hsq : μ^2 ≤ μ := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hμ1)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq hb₃.1)
    _ = _ := by ring

/-- Each pair of unit tangent slots of the actual divided metric difference
has the same C^J budget as the full Gram operator. -/
theorem dividedMetric_native_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (P W : D → V) (A B μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hP : ContDiffOn ℝ (J+1 : ℕ) P O) (hW : ContDiffOn ℝ (J+1 : ℕ) W O)
    (hA : WeightedJetBound (J+1) nativeScale S P A)
    (hB : WeightedJetBound (J+1) nativeScale S W B) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedJetBound J nativeScale S (fun x =>
      (coordinateGram (μ • P + μ^2 • W) x v w - coordinateGram (μ • P) x v w) / μ^2)
      (μ * (2^J * (2*A*B + B^2))) := by
  have hR := dividedChange_native_jets J O S hO hSO P W A B μ hμ hμ1 hP hW hA hB
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  have hG (Y : D → V) (hY : ContDiffOn ℝ (J+1 : ℕ) Y O) : ContDiffOn ℝ J (gramOperator Y) O := by
    have hd : ContDiffOn ℝ J (fderiv ℝ Y) O := hY.fderiv_of_isOpen hO (by simp)
    exact (adj.contDiff.comp_contDiffOn hd).clm_comp hd
  have hbase : ContDiffOn ℝ (J+1 : ℕ) (μ • P) O := hP.const_smul μ
  have htang : ContDiffOn ℝ (J+1 : ℕ) (μ^2 • W) O := hW.const_smul (μ^2)
  have hsum : ContDiffOn ℝ (J+1 : ℕ) (μ • P + μ^2 • W) O := hbase.add htang
  have hsch : ContDiffOn ℝ J (dividedChange P W μ) O :=
    ((hG _ hsum).sub (hG _ hbase)).const_smul ((μ^2)⁻¹)
  let ev : (D →L[ℝ] D) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ D w)
  have hev : ‖ev‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    change ‖inner ℝ v (L w)‖ ≤ 1 * ‖L‖
    calc
      _ ≤ ‖v‖ * ‖L w‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖L‖ * 1) := mul_le_mul hv
        ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have he : (fun x => (coordinateGram (μ • P + μ^2 • W) x v w -
      coordinateGram (μ • P) x v w) / μ^2) = ev ∘ dividedChange P W μ := by
    funext x
    exact (dividedChange_pair P W μ x v w).symm
  refine ⟨hR.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [he, ev.iteratedFDeriv_comp_left (hsch.contDiffAt (hO.mem_nhds (hSO hx))) hj']
  simp only [one_pow, one_mul]
  calc
    _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (dividedChange P W μ) x‖ := ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (dividedChange P W μ) x‖ := mul_le_mul_of_nonneg_right hev (norm_nonneg _)
    _ ≤ _ := by simpa [nativeScale] using hR.2 j hj x hx

end CriticalEmbedding.Installation.TangentGramJets
