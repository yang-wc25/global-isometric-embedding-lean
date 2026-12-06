import CriticalEmbedding.ThirdBatch07.MixedGramJets
import CriticalEmbedding.Installation.NativeCircleTensor
import CriticalEmbedding.Installation.SlowRadius

/-! # The full native bilinear Gram of the terminal mixed packet

The same constant controls the full derivative of the bilinear form in every
grade through J. Its evaluation in each pair of slots is the Gram of the
two actual packet maps on the native chart.
-/

noncomputable section

open Manifold
open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Reference
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.ThirdBatch07.MixedGramJets

namespace CriticalEmbedding.ThirdBatch07.MixedGramTensor

variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

set_option synthInstance.maxHeartbeats 100000 in
/-- A full tensor bound from the original profile and old-column budgets on one buffer. -/
theorem packet_gram_cross_divided_tensor_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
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
      (fun x => (μ ^ 2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C) := by
  intro main donor
  let G (F : D → V) (x : D) : Form := nativeChartGramForm (fderiv ℝ F x)
  let T (x : D) : Form := (μ ^ 2)⁻¹ • (G (main + donor) x - G main x - G donor x)
  let K := (((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
      (2 * t + t ^ 2)) / C
  change JetBudget J nativeScale O S T K
  have hm : ContDiffOn ℝ (J+1 : ℕ) (packetPosition s a U) O := by
    apply ContDiffOn.sum
    intro i hi
    exact (ha i hi).1.smul (hU i hi)
  have hd : ContDiffOn ℝ (J+1 : ℕ) (packetPosition z b W) O := by
    apply ContDiffOn.sum
    intro j hj
    exact (hb j hj).1.smul (hW j hj)
  have hM : ContDiffOn ℝ (J+1 : ℕ) main O := hm.const_smul μ
  have hD : ContDiffOn ℝ (J+1 : ℕ) donor O := hd.const_smul (μ/(2*C))
  have hG (F : D → V) (hF : ContDiffOn ℝ (J+1 : ℕ) F O) : ContDiffOn ℝ J (G F) O := by
    have hDF : ContDiffOn ℝ J (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by simp)
    let L : (D →L[ℝ] V) →L[ℝ] V →L[ℝ] D →L[ℝ] ℝ := ContinuousLinearMap.toSesqForm
    have hL : ContDiffOn ℝ J (fun x => L (fderiv ℝ F x)) O :=
      L.contDiff.comp_contDiffOn hDF
    exact hL.clm_comp hDF
  have hT : ContDiffOn ℝ J T O :=
    (((hG _ (hM.add hD)).sub (hG _ hM)).sub (hG _ hD)).const_smul ((μ^2)⁻¹)
  have hg (F : D → V) (x v w : D) : G F x v w = coordinateGram F x v w := by
    rw [coordinateGram, GlobalEmbedding.Paper.inducedMetric_apply, mfderiv_eq_fderiv]
    rfl
  have hvalue (x v w : D) :
      T x v w = (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2 := by
    change (μ ^ 2)⁻¹ * (G (main + donor) x v w - G main x v w - G donor x v w) = _
    rw [hg, hg, hg, div_eq_mul_inv, mul_comm]
  have hs (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      WeightedJetBound J nativeScale S (fun x => T x v w) K := by
    have hslots := packet_gram_cross_divided_jets J O S hO hSO s z a U b W A P B Q μ C t
      hμ hC ht v w hv hw ha hU bU hdU hb hW bW hdW horth
    simpa only [hvalue] using hslots.2
  exact ⟨hT, NativeCircleTensor.norm_jet_of_unit_slots T J O S hO hSO hT K
    (hs 0 0 (by simp) (by simp)).1 hs⟩

end CriticalEmbedding.ThirdBatch07.MixedGramTensor
