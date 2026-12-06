import CriticalEmbedding.ThirdBatch07.TerminalMixedGram
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # Jets of the terminal main–donor cross term

The normalized cross term compares the actual Gram of the sum with the two
self-Grams in the same native chart. Each surviving product differentiates
at least one old frame column.
-/

noncomputable section

open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.ThirdBatch07.MixedGramJets

variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem amplitude_jets {J : ℕ} {O S : Set D} {f : D → ℝ} {A : ℝ}
    (hf : JetBudget (J + 1) nativeScale O S f A) :
    JetBudget J nativeScale O S f A ∧ positiveJets J S f A := by
  have hJ : (J : ℕ∞ω) ≤ (J + 1 : ℕ) := by simp
  refine ⟨⟨hf.1.of_le hJ, hf.2.1, ?_⟩, hf.2.1, ?_⟩
  · intro j hj
    exact hf.2.2 j (by omega)
  · intro j hj x hx
    simpa [nativeScale] using hf.2.2 (j + 1) (by omega) x hx

/-- All three ordered remainder terms, with the separate contributions of
one or two differentiated old frame columns. -/
theorem mixedRowRemainder_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O)
    (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (A P B Q t : ℝ) (ht : 0 ≤ t)
    (ha : JetBudget (J + 1) nativeScale O S a A)
    (hU : ContDiffOn ℝ (J + 1 : ℕ) U O)
    (bU : WeightedJetBound J nativeScale S U P)
    (hdU : positiveJets J S U (t * P))
    (hb : JetBudget (J + 1) nativeScale O S b B)
    (hW : ContDiffOn ℝ (J + 1 : ℕ) W O)
    (bW : WeightedJetBound J nativeScale S W Q)
    (hdW : positiveJets J S W (t * Q)) :
    JetBudget J nativeScale O S (mixedRowRemainder a U b W v w)
      (((2 : ℝ) ^ J) ^ 3 * (A * P) * (B * Q) * (2 * t + t ^ 2)) := by
  obtain ⟨a₀, a₁⟩ := amplitude_jets ha
  obtain ⟨b₀, b₁⟩ := amplitude_jets hb
  have da := first_slot_jets J O S hO hSO a v hv A ha.1 a₁
  have db := first_slot_jets J O S hO hSO b w hw B hb.1 b₁
  have dU := first_slot_jets J O S hO hSO U v hv (t * P) hU hdU
  have dW := first_slot_jets J O S hO hSO W w hw (t * Q) hW hdW
  have grade : (J : ℕ∞ω) ≤ (J + 1 : ℕ) := by simp
  have ub : JetBudget J nativeScale O S U P := ⟨hU.of_le grade, bU⟩
  have wb : JetBudget J nativeScale O S W Q := ⟨hW.of_le grade, bW⟩
  have mainFast := JetBudget.smul hO hSO da ub
  have mainSlow := JetBudget.smul hO hSO a₀ dU
  have donorFast := JetBudget.smul hO hSO db wb
  have donorSlow := JetBudget.smul hO hSO b₀ dW
  have fastSlow := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) mainFast donorSlow
  have slowFast := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) mainSlow donorFast
  have slowSlow := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) mainSlow donorSlow
  have full := JetBudget.add hO hSO (JetBudget.add hO hSO fastSlow slowFast) slowSlow
  refine ⟨full.1, ?_, ?_⟩
  · have hA := ha.2.1
    have hB := hb.2.1
    have hP := bU.1
    have hQ := bW.1
    positivity
  · intro j hj x hx
    exact (full.2.2 j hj x hx).trans_eq (by ring)

private theorem sum_jets {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (s : Finset ι) (f : ι → D → ℝ) (p : ι → ℝ)
    (h : ∀ i ∈ s, JetBudget J nativeScale O S (f i) (p i)) :
    JetBudget J nativeScale O S (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, p i) := by
  refine ⟨ContDiffOn.sum (fun i hi => (h i hi).1), Finset.sum_nonneg (fun i hi => (h i hi).2.1), ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have nx := hO.mem_nhds (hSO hx)
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((h i hi).1.contDiffAt nx).of_le hj')]
  simp only [one_pow, one_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  simpa [nativeScale] using (h i hi).2.2 j hj x hx

private theorem congr_jets {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → ℝ} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ x ∈ O, f x = g x) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj x hx
  have eqNear : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy using he y hy
  rw [(eqNear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

/-- The divided Gram of the two packets on fixed unit slots. The two
orientations are summed before division by the common amplitude squared. -/
theorem packet_gram_cross_divided_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ s, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (U i) O)
    (bU : ∀ i ∈ s, WeightedJetBound J nativeScale S (U i) (P i))
    (hdU : ∀ i ∈ s, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ z, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J + 1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (hdW : ∀ j ∈ z, positiveJets J S (W j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (W j x) = 0) :
    let main := μ • packetPosition s a U
    let donor := (μ / (2 * C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C) := by
  classical
  let cost (i : ι) (j : κ) := (((2 : ℝ) ^ J) ^ 3 * (A i * P i) * (B j * Q j) * (2 * t + t ^ 2))
  let pair (i : ι) (j : κ) (x : D) :=
    mixedRowRemainder (a i) (U i) (b j) (W j) v w x +
      mixedRowRemainder (a i) (U i) (b j) (W j) w v x
  have hpair (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ z) :
      JetBudget J nativeScale O S (pair i j) (2 * cost i j) := by
    have direct (u u' : D) (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :=
      mixedRowRemainder_jets J O S hO hSO (a i) (U i) (b j) (W j) u u' hu hu'
        (A i) (P i) (B j) (Q j) t ht (ha i hi) (hU i hi) (bU i hi) (hdU i hi)
        (hb j hj) (hW j hj) (bW j hj) (hdW j hj)
    exact JetBudget.le (JetBudget.add hO hSO (direct v w hv hw) (direct w v hw hv))
      (le_of_eq (by dsimp [cost]; ring))
  let total (x : D) := ∑ i ∈ s, ∑ j ∈ z, pair i j x
  have summed : JetBudget J nativeScale O S total (∑ i ∈ s, ∑ j ∈ z, 2 * cost i j) :=
    sum_jets hO hSO s _ _ (fun i hi => sum_jets hO hSO z (pair i) _ (hpair i hi))
  let K := ((2 : ℝ) ^ J) ^ 3 * (2 * t + t ^ 2)
  have innerCost (i : ι) :
      ∑ j ∈ z, 2 * cost i j = (2 * K * (A i * P i)) * ∑ j ∈ z, B j * Q j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [K, cost]
    ring
  have totalCost : ∑ i ∈ s, ∑ j ∈ z, 2 * cost i j =
      ((2 * K) * (∑ j ∈ z, B j * Q j)) * ∑ i ∈ s, A i * P i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [innerCost]
    ring
  have scaled := JetBudget.const_smul hO hSO (1 / (2 * C)) summed
  have price : |1 / (2 * C)| * (∑ i ∈ s, ∑ j ∈ z, 2 * cost i j) ≤
      (((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * C)), totalCost]
    apply le_of_eq
    dsimp [K]
    field_simp [hC.ne']
  apply congr_jets hO hSO (JetBudget.le scaled price)
  intro x hx
  have nx := hO.mem_nhds hx
  have hn : ((J + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have id := packet_gram_cross s z a U b W μ C v w x
    (fun i hi => ((ha i hi).1.contDiffAt nx).differentiableAt hn)
    (fun i hi => ((hU i hi).contDiffAt nx).differentiableAt hn)
    (fun j hj => ((hb j hj).1.contDiffAt nx).differentiableAt hn)
    (fun j hj => ((hW j hj).contDiffAt nx).differentiableAt hn)
    (horth x hx)
  dsimp only at id ⊢
  rw [id]
  change μ ^ 2 / (2 * C) * total x / μ ^ 2 = (1 / (2 * C)) * total x
  field_simp [hμ, hC.ne']

end CriticalEmbedding.ThirdBatch07.MixedGramJets
