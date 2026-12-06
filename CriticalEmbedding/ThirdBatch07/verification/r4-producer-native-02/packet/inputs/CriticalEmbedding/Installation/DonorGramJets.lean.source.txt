import CriticalEmbedding.Installation.DonorJets
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # H7 Gram cost of superposed strong donors

The functions in this file are already expressed in the terminal native
coordinate y of TeX 2124. Their derivative budgets are for that variable.
The Gram operator represents the whole metric of the summed position,
including the cross terms from donors with intersecting supports.
-/

noncomputable section

open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.DonorJets

namespace CriticalEmbedding.Installation.DonorGramJets

/-- The terminal native coordinate is the unit used for the derivative of a
position. The physical scale has already been used to define that coordinate. -/
abbrev nativeScale : {r : ℝ // 0 < r} := ⟨1, zero_lt_one⟩

variable {X A B G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem bilinear_native_jets (J : ℕ) (O S : Set X) (hO : IsOpen O) (hSO : S ⊆ O)
    (L : A →L[ℝ] B →L[ℝ] G) (hL : ‖L‖ ≤ 1) (f : X → A) (g : X → B)
    (hf : ContDiffOn ℝ J f O) (hg : ContDiffOn ℝ J g O)
    (P Q : ℝ) (hbP : WeightedJetBound J nativeScale S f P)
    (hbQ : WeightedJetBound J nativeScale S g Q) :
    WeightedJetBound J nativeScale S (fun y => L (f y) (g y)) (2^J * P * Q) := by
  refine ⟨mul_nonneg (mul_nonneg (by positivity) hbP.1) hbQ.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg
    hO.uniqueDiffOn (hSO hx) hj' hL
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO (hSO hx)] at h
  simp only [one_pow, one_mul]
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * P * Q := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have hp : ‖iteratedFDeriv ℝ i f x‖ ≤ P := by
        simpa [nativeScale] using hbP.2 i (hij.trans hj) x hx
      have hq : ‖iteratedFDeriv ℝ (j-i) g x‖ ≤ Q := by
        simpa [nativeScale] using hbQ.2 _ ((Nat.sub_le _ _).trans hj) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
        (norm_nonneg _) (mul_nonneg (by positivity) hbP.1)
    _ = 2^j * P * Q := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hbP.1) hbQ.1

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The derivative is the full linear map of this physical donor in native
coordinates. Its J-jet costs one input order for the position. -/
theorem donor_velocity_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (a : D → ℝ) (U : D → V) (μ C P Q : ℝ) (hμ : 0 ≤ μ) (hC : 0 < C)
    (ha : ContDiffOn ℝ (J+1 : ℕ) a O) (hU : ContDiffOn ℝ (J+1 : ℕ) U O)
    (hP : WeightedJetBound (J+1) nativeScale S a P)
    (hQ : WeightedJetBound (J+1) nativeScale S U Q) :
    ContDiffOn ℝ J (fderiv ℝ (position U a μ C)) O ∧
      WeightedJetBound J nativeScale S (fderiv ℝ (position U a μ C))
        ((μ/(2*C)) * (2^(J+1) * P * Q)) := by
  let p := fun y => a y • U y
  have hps : ContDiffOn ℝ (J+1 : ℕ) p O := ha.smul hU
  have hpb : WeightedJetBound (J+1) nativeScale S p (2^(J+1) * P * Q) :=
    bilinear_native_jets (J+1) O S hO hSO (ContinuousLinearMap.lsmul ℝ ℝ)
      ContinuousLinearMap.opNorm_lsmul_le a U ha hU P Q hP hQ
  have hscale : 0 ≤ μ/(2*C) := div_nonneg hμ (by positivity)
  have heq : position U a μ C = (μ/(2*C)) • p := by
    funext y
    exact mul_smul _ _ _
  have hZ : ContDiffOn ℝ (J+1 : ℕ) (position U a μ C) O := by
    rw [heq]
    exact hps.const_smul (μ/(2*C))
  refine ⟨hZ.fderiv_of_isOpen hO (by simp), mul_nonneg hscale hpb.1, ?_⟩
  intro j hj x hx
  have hk : (j + 1 : ℕ) ≤ J + 1 := by omega
  have hk' : ((j+1 : ℕ) : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hk
  simp only [one_pow, one_mul, norm_iteratedFDeriv_fderiv]
  rw [heq, iteratedFDeriv_const_smul_apply ((hps.contDiffAt (hO.mem_nhds (hSO hx))).of_le hk'),
    norm_smul, Real.norm_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ hscale
  simpa [nativeScale] using hpb.2 (j+1) hk x hx

variable {ι : Type*}

/-- The physical position is summed before computing its Gram. -/
def totalPosition (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V) (μ C : ℝ) (x : D) : V :=
  ∑ i ∈ s, position (U i) (a i) μ C x

/-- The Riesz operator of the actual donor Gram on the native tangent space. -/
def gramOperator (Z : D → V) (x : D) : D →L[ℝ] D :=
  (fderiv ℝ Z x).adjoint.comp (fderiv ℝ Z x)

/-- Pairing the Gram operator gives the geometric induced metric. -/
theorem gramOperator_pair (Z : D → V) (x v w : D) :
    inner ℝ v (gramOperator Z x w) = coordinateGram Z x v w := by
  rw [coordinateGram, GlobalEmbedding.Paper.inducedMetric_apply, mfderiv_eq_fderiv]
  exact (fderiv ℝ Z x).adjoint_inner_right _ _

/-- Every ordered pair contributes, including both orders of overlapping
donors. Orthogonality and distinct phases are unnecessary. -/
theorem total_gram_ordered (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V)
    (μ C : ℝ) (x v w : D)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x)
    (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x) :
    coordinateGram (totalPosition s a U μ C) x v w =
      ∑ i ∈ s, ∑ l ∈ s, inner ℝ (fderiv ℝ (position (U i) (a i) μ C) x v)
        (fderiv ℝ (position (U l) (a l) μ C) x w) := by
  have hz i (hi : i ∈ s) : DifferentiableAt ℝ (position (U i) (a i) μ C) x :=
    ((ha i hi).const_mul _).smul (hU i hi)
  rw [← gramOperator_pair, gramOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (fderiv ℝ (fun y => ∑ i ∈ s, position (U i) (a i) μ C y) x v)
    (fderiv ℝ (fun y => ∑ i ∈ s, position (U i) (a i) μ C y) x w) = _
  rw [fderiv_fun_sum hz]
  simp only [sum_apply, sum_inner, inner_sum]
  exact Finset.sum_comm

/-- The full operator norm and all material derivatives through J retain
both factors mu/(2C). The remaining factor uses only the grade and the
budgets of the original native profiles. -/
theorem total_gram_jets (s : Finset ι) (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (a : ι → D → ℝ) (U : ι → D → V) (μ C : ℝ) (hμ : 0 ≤ μ) (hC : 0 < C)
    (P Q : ι → ℝ) (ha : ∀ i ∈ s, ContDiffOn ℝ (J+1 : ℕ) (a i) O)
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J+1 : ℕ) (U i) O)
    (hP : ∀ i ∈ s, WeightedJetBound (J+1) nativeScale S (a i) (P i))
    (hQ : ∀ i ∈ s, WeightedJetBound (J+1) nativeScale S (U i) (Q i)) :
    WeightedJetBound J nativeScale S (gramOperator (totalPosition s a U μ C))
      (μ^2 / C ^ 2 * (2^J / 4 * (∑ i ∈ s, 2^(J+1) * P i * Q i)^2)) := by
  let T := totalPosition s a U μ C
  let Z := fun i => position (U i) (a i) μ C
  let L := fderiv ℝ T
  let bound := fun i => 2^(J+1) * P i * Q i
  let K := (μ/(2*C)) * ∑ i ∈ s, bound i
  have hjZ i (hi : i ∈ s) := donor_velocity_jets J O S hO hSO (a i) (U i) μ C (P i) (Q i)
    hμ hC (ha i hi) (hU i hi) (hP i hi) (hQ i hi)
  have hZ i (hi : i ∈ s) : ContDiffOn ℝ (J+1 : ℕ) (Z i) O :=
    (contDiffOn_const.mul (ha i hi)).smul (hU i hi)
  have hT : ContDiffOn ℝ (J+1 : ℕ) T O := ContDiffOn.sum hZ
  have hL : ContDiffOn ℝ J L O := hT.fderiv_of_isOpen hO (by simp)
  have hK : 0 ≤ K := mul_nonneg (div_nonneg hμ (by positivity))
    (Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (by positivity) (hP i hi).1) (hQ i hi).1)
  have hb : WeightedJetBound J nativeScale S L K := by
    refine ⟨hK, ?_⟩
    intro j hj x hx
    have nx := hO.mem_nhds (hSO hx)
    have he : L =ᶠ[𝓝 x] fun y => ∑ i ∈ s, fderiv ℝ (Z i) y := by
      filter_upwards [nx] with y hy
      apply fderiv_fun_sum
      intro i hi
      exact ((hZ i hi).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (fun i hi => (((hjZ i hi).1.contDiffAt nx).of_le hj'))]
    simp only [one_pow, one_mul]
    apply (norm_sum_le _ _).trans
    change _ ≤ (μ/(2*C)) * ∑ i ∈ s, bound i
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa [nativeScale, bound, Z] using (hjZ i hi).2.2 j hj x hx
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  let M := fun y => (L y).adjoint
  have hM : ContDiffOn ℝ J M O := adj.contDiff.comp_contDiffOn hL
  have hMb : WeightedJetBound J nativeScale S M K := by
    refine ⟨hK, ?_⟩
    intro j hj x hx
    have he : ‖iteratedFDeriv ℝ j M x‖ = ‖iteratedFDeriv ℝ j L x‖ :=
      adj.norm_iteratedFDeriv_comp_left L x j
    rw [he]
    exact hb.2 j hj x hx
  have h := bilinear_native_jets J O S hO hSO (ContinuousLinearMap.compL ℝ D V D)
    (ContinuousLinearMap.norm_compL_le ℝ D V D) M L hM hL K K hMb hb
  change WeightedJetBound J nativeScale S (gramOperator T) (2^J * K * K) at h
  convert h using 1
  dsimp only [K, bound]
  ring


/-- On a pair of unit test slots this is the C^J estimate for the physical
induced metric and, separately, for its complete ordered inner-product sum. -/
theorem total_metric_and_ordered_jets (s : Finset ι) (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (a : ι → D → ℝ) (U : ι → D → V)
    (μ C : ℝ) (hμ : 0 ≤ μ) (hC : 0 < C) (P Q : ι → ℝ)
    (ha : ∀ i ∈ s, ContDiffOn ℝ (J+1 : ℕ) (a i) O)
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J+1 : ℕ) (U i) O)
    (hP : ∀ i ∈ s, WeightedJetBound (J+1) nativeScale S (a i) (P i))
    (hQ : ∀ i ∈ s, WeightedJetBound (J+1) nativeScale S (U i) (Q i))
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let T := totalPosition s a U μ C
    let Z := fun i => position (U i) (a i) μ C
    let budget := μ^2/C ^ 2 * (2^J / 4 * (∑ i ∈ s, 2^(J+1) * P i * Q i)^2)
    WeightedJetBound J nativeScale S (fun x => coordinateGram T x v w) budget ∧
      WeightedJetBound J nativeScale S (fun x => ∑ i ∈ s, ∑ l ∈ s,
        inner ℝ (fderiv ℝ (Z i) x v) (fderiv ℝ (Z l) x w)) budget := by
  intro T Z budget
  have hG := total_gram_jets s J O S hO hSO a U μ C hμ hC P Q ha hU hP hQ
  have hZi i (hi : i ∈ s) : ContDiffOn ℝ (J+1 : ℕ) (Z i) O :=
    (contDiffOn_const.mul (ha i hi)).smul (hU i hi)
  have hT : ContDiffOn ℝ (J+1 : ℕ) T O := ContDiffOn.sum hZi
  have hL : ContDiffOn ℝ J (fderiv ℝ T) O := hT.fderiv_of_isOpen hO (by simp)
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  have hGS : ContDiffOn ℝ J (gramOperator T) O :=
    (adj.contDiff.comp_contDiffOn hL).clm_comp hL
  let ev : (D →L[ℝ] D) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ D w)
  have hev : ‖ev‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    change ‖inner ℝ v (L w)‖ ≤ 1 * ‖L‖
    calc
      _ ≤ ‖v‖ * ‖L w‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖L‖ * 1) := mul_le_mul hv
        ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have eq : (fun x => coordinateGram T x v w) = ev ∘ gramOperator T := by
    funext x
    exact (gramOperator_pair T x v w).symm
  have hm : WeightedJetBound J nativeScale S (fun x => coordinateGram T x v w) budget := by
    refine ⟨hG.1, ?_⟩
    intro j hj x hx
    have hsm := hGS.contDiffAt (hO.mem_nhds (hSO hx))
    have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
    rw [eq, ev.iteratedFDeriv_comp_left hsm hj']
    simp only [one_pow, one_mul]
    calc
      _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (gramOperator T) x‖ := ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ j (gramOperator T) x‖ :=
        mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ ≤ budget := by simpa [nativeScale] using hG.2 j hj x hx
  refine ⟨hm, hm.1, ?_⟩
  intro j hj x hx
  have he : (fun y => coordinateGram T y v w) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ s, ∑ l ∈ s, inner ℝ (fderiv ℝ (Z i) y v) (fderiv ℝ (Z l) y w) := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy
    exact total_gram_ordered s a U μ C y v w
      (fun i hi => ((ha i hi).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
      (fun i hi => ((hU i hi).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
  rw [← (he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hm.2 j hj x hx
end CriticalEmbedding.Installation.DonorGramJets
