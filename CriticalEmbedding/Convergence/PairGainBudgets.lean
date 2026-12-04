import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain

/-! Common high-order prices for the actual coupled smoother on one finite atlas. -/

noncomputable section
open Manifold Bundle Set MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) pairGainChartSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

/-- Uniform over all widths and centers once the two data prices and observing
atlas constants are fixed. Each kernel-derivative budget uses the same kernel. -/
def pairGainBudget (n M₀ m O : ℕ) (P J BD BW : ℝ) : ℝ :=
  let K := smoothingKernel n M₀
  let kc := kernelJetBudget volume K
  ∑ j ∈ Finset.range (m+1),
    (max 0 (tensorAtlasGainCost j O P J (kc j) * BD) +
      max 0 (atlasJetCost O P J (j+1) * kc (j-2) * BW))

theorem pairGainBudget_nonneg (n M₀ m O : ℕ) (P J BD BW : ℝ) :
    0 ≤ pairGainBudget n M₀ m O P J BD BW :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (le_max_left _ _) (le_max_left _ _))

private theorem gain_prices (n M₀ m O j : ℕ) (hj : j ≤ m) (P J BD BW : ℝ) :
    let kc := kernelJetBudget volume (smoothingKernel n M₀)
    let C := pairGainBudget n M₀ m O P J BD BW
    tensorAtlasGainCost j O P J (kc j) * BD ≤ C ∧
      atlasJetCost O P J (j+1) * kc (j-2) * BW ≤ C := by
  intro kc C
  let d := fun l : ℕ => max 0 (tensorAtlasGainCost l O P J (kc l) * BD)
  let w := fun l : ℕ => max 0 (atlasJetCost O P J (l+1) * kc (l-2) * BW)
  have dn (l : ℕ) : 0 ≤ d l := le_max_left _ _
  have wn (l : ℕ) : 0 ≤ w l := le_max_left _ _
  have here : d j + w j ≤ C := Finset.single_le_sum (f := fun l => d l+w l)
    (fun l _ => add_nonneg (dn l) (wn l)) (Finset.mem_range.mpr (by omega))
  exact ⟨(le_max_right _ _).trans ((le_add_of_nonneg_right (wn j)).trans here),
    (le_max_right _ _).trans ((le_add_of_nonneg_left (dn j)).trans here)⟩

private theorem weighted_gain_of_unweighted {b C Z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hC : 0 ≤ C) (j p : ℕ) (hp : p ≤ j) (paid : Z ≤ C*(b⁻¹)^p) : b^j*Z ≤ C := by
  have cancel : b^p*(b⁻¹)^p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow]
  calc
    _ ≤ b^j*(C*(b⁻¹)^p) := mul_le_mul_of_nonneg_left paid (pow_nonneg hb.le _)
    _ = (b^(j-p)*C)*(b^p*(b⁻¹)^p) := by
      conv_lhs => rw [show j = (j-p)+p from (Nat.sub_add_cancel hp).symm, pow_add]
      ring
    _ ≤ C := by rw [cancel, mul_one]; exact mul_le_of_le_one_left hC (pow_le_one₀ hb.le hb1)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The zeroth input norm for D and the first four jet norms for W supply
all smoothed high prices in one actual operation. For displacement order j+1
the gain lemma differentiates the kernel j−2 times. The outgoing weight in
the history estimate still has j powers of b. -/
theorem smoothedCorrectionPair_high_budgets {ι : Type*} [Fintype ι]
    (M₀ m O : ℕ) {P J BD BW : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hBD : 0 ≤ BD) (hBW : 0 ≤ BW)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ) (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E n → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target) (hθ1 : ∀ i w, |θ i w| ≤ 1)
    (ob : OpenPartialHomeomorph M (E n)) (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (z : E n) (hz : z ∈ ob.target) (hO : (part.fintsupport (ob.symm z)).card ≤ O)
    (hp : ∀ i ∈ part.fintsupport (ob.symm z), ∀ r ≤ m+1,
      ‖iteratedFDeriv ℝ r ((part i) ∘ ob.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (ob.symm z), ∀ r, 1 ≤ r → r ≤ m+1 →
      ‖iteratedFDeriv ℝ r ((e i) ∘ ob.symm) z‖ ≤ J^r)
    (U V : ι → Set (E n)) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ part.fintsupport (ob.symm z), e i (ob.symm z) ∈ U i)
    (hone : ∀ i ∈ part.fintsupport (ob.symm z), EqOn (θ i) (fun _ => 1) (V i))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbuf : ∀ i ∈ part.fintsupport (ob.symm z), ∀ w ∈ U i, ∀ y ∈ tsupport (smoothingKernel n M₀),
      w-b•y ∈ V i)
    (W : M → E (criticalDim n)) (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hD : ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection D.val x)))
    (hDzero : ∀ i ∈ part.fintsupport (ob.symm z), ∀ w ∈ V i,
      ‖chartTensorField (e i) D.val w‖ ≤ BD)
    (hWthree : ∀ i ∈ part.fintsupport (ob.symm z), ∀ r ≤ 3, ∀ w ∈ V i,
      ‖iteratedFDeriv ℝ r (W ∘ (e i).symm) w‖ ≤ BW) :
    let pair := smoothedCorrectionPair M₀ b part e θ W D
    let C := pairGainBudget n M₀ m O P J BD BW
    (∀ j ≤ m, b^j * ‖iteratedFDeriv ℝ j (chartTensorField ob pair.2.val) z‖ ≤ C) ∧
    ∀ j ≤ m, 2 ≤ j → b^j*‖iteratedFDeriv ℝ (j+1) (pair.1 ∘ ob.symm) z‖ ≤ C := by
  intro pair C
  let K := smoothingKernel n M₀
  have hK := smoothingKernel_spec n M₀
  have hC : 0 ≤ C := pairGainBudget_nonneg n M₀ m O P J BD BW
  constructor
  · intro j hj
    have hprice := (gain_prices n M₀ m O j hj P J BD BW).1
    have h := maximalChartTensorSmoothing_high_gain part e he hpart θ hθ hs hθ1 ob hob hz j O
      hP hJ hO (fun i hi r hr => hp i hi r (by omega)) (fun i hi r hr hr' => ht i hi r hr (by omega))
      U V hU hV hmem volume hK.1 hK.2.1 hb hb1 hbuf (continuousTensorSection D.val) hD hBD (by
        intro i hi w hw
        rw [← chartTensorField_eq_maximalCoordinates]
        exact hDzero i hi w hw)
    apply weighted_gain_of_unweighted hb hb1 hC j j le_rfl
    rw [chartTensorField_eq_maximalCoordinates]
    exact h.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprice (pow_nonneg (inv_nonneg.mpr hb.le) _))
  · intro j hj hj2
    have horder : 3+(j-2) = j+1 := by omega
    have hprice := (gain_prices n M₀ m O j hj P J BD BW).2
    have h := chartSmoothing_displacement_high_gain part e he hpart θ hθ hc hs ob hob hz (j-2) O
      hP hJ hO (fun i hi r hr => hp i hi r (by omega)) (fun i hi r hr hr' => ht i hi r hr (by omega))
      U V hU hV hmem hone volume hK.1 hK.2.1 hb hb1 hbuf W hW hBW hWthree
    rw [horder] at h
    apply weighted_gain_of_unweighted hb hb1 hC j (j-2) (by omega)
    exact h.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprice (pow_nonneg (inv_nonneg.mpr hb.le) _))

#print axioms pairGainBudget_nonneg
#print axioms smoothedCorrectionPair_high_budgets
end CriticalEmbedding.Convergence
end
