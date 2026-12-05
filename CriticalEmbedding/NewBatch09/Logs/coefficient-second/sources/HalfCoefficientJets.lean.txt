import CriticalEmbedding.NewBatch09.Normal.InImageCoefficients
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.UniformPolar
import Smoothing.WeightedActualGram

/-! Quantitative material jets of the actual half-Gram coefficient.
The lower singular-value reserve is imposed on the given operator field.
Its weighted derivative table and the forcing table determine the price. -/

noncomputable section
set_option autoImplicit false
open Filter Set GlobalEmbedding.Paper GlobalEmbedding.Continuation
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch09

open Installation

/-- Apply the adjoint of the actual Gram reconstruction to the forcing and
multiply by the half required by the two ordered strain terms. -/
def halfCoefficientJetBudget (J : ℕ) (a M W : ℝ) : ℝ :=
  (1/2 : ℝ) * 2^J * (2^J * M * slowInverseMajorant (a^2)⁻¹ (2^J * M^2) J) * W

theorem halfCoefficientJetBudget_nonneg (J : ℕ) (a M W : ℝ) (hM : 0 ≤ M) (hW : 0 ≤ W) :
    0 ≤ halfCoefficientJetBudget J a M W := by
  have hI := slowInverseMajorant_nonneg (inv_nonneg.mpr (sq_nonneg a))
    (by positivity : 0 ≤ (2 : ℝ)^J * M^2) J
  unfold halfCoefficientJetBudget
  positivity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The coefficient uses the adjoint of the published reconstruction on
every injective frame, regardless of whether the input lies in its image. -/
theorem halfFrameCoefficient_eq_adjoint_freeGram (A : E →L[ℝ] H) (w : H) (hinj : Function.Injective A) :
    halfFrameCoefficient A w = (1/2 : ℝ) • (freeGramRightInverse A).adjoint w := by
  rw [halfFrameCoefficient, freeGramRightInverse_adjoint A hinj,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply]

/-- The actual numerical frame reserve supplies the inverse Gram bound.
The resulting explicit price applies to every order through J on the whole
open window for the very same half-coefficient field. -/
theorem halfFrameCoefficient_weightedJetBound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : D → E →L[ℝ] H) (w : D → H) {O : Set D} (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A O) (hw : ContDiffOn ℝ ∞ w O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (B a M W : ℝ) (ha : 0 < a)
    (hclass : ∀ x ∈ O, A x ∈ FirstJetClass.firstJets B a)
    (hAjet : WeightedJetBound J δ O A M) (hwjet : WeightedJetBound J δ O w W) :
    ContDiffOn ℝ ∞ (fun x => halfFrameCoefficient (A x) (w x)) O ∧
      WeightedJetBound J δ O (fun x => halfFrameCoefficient (A x) (w x))
        (halfCoefficientJetBudget J a M W) := by
  let L := (2 : ℝ)^J * M * slowInverseMajorant (a^2)⁻¹ (2^J * M^2) J
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by positivity) hAjet.1)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr (sq_nonneg a)) (by positivity) J)
  have hinj (x) (hx : x ∈ O) : Function.Injective (A x) :=
    UniformPolar.injective_of_lower (A x) a ha (hclass x hx).2
  have hreserve (x) (hx : x ∈ O) (v : E) : a^2 * ‖v‖^2 ≤ ‖A x v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) ((hclass x hx).2 v) _
  obtain ⟨hG, hGb⟩ := actual_freeGramRightInverse_slow_jets A O hO hA J (δ : ℝ)
    (a^2) M δ.property (sq_pos_of_pos ha) hAjet.1 hreserve hAjet.2
  let G := fun z => freeGramRightInverse (A z)
  let Adj : (E →L[ℝ] H) →L[ℝ] (H →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := H)).toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiffOn ℝ ∞ (fun z => (G z).adjoint) O := Adj.contDiff.comp_contDiffOn hG
  have hgb := actual_adjoint_slow_jets G J (δ : ℝ) L O hGb
  let u := fun z => (G z).adjoint (w z)
  have hu : ContDiffOn ℝ ∞ u O := hg.clm_apply hw
  refine ⟨contDiffOn_halfFrameCoefficient A w hA hw hinj,
    halfCoefficientJetBudget_nonneg J a M W hAjet.1 hwjet.1, ?_⟩
  intro k hk x hx
  have hnear : (fun y => halfFrameCoefficient (A y) (w y)) =ᶠ[𝓝 x] (1/2 : ℝ) • u :=
    Filter.eventually_of_mem (hO.mem_nhds hx)
      (fun y hy => halfFrameCoefficient_eq_adjoint_freeGram (A y) (w y) (hinj y hy))
  have hpaid : (δ : ℝ)^k * ‖iteratedFDeriv ℝ k u x‖ ≤ 2^k * L * W :=
    scaled_clm_apply O hO (fun y => (G y).adjoint) w hg hw k 0 (δ : ℝ) L W δ.property.le
      (fun i hi => hgb i (hi.trans hk) x hx)
      (fun i hi => by simpa only [Nat.add_zero] using hwjet.2 i (hi.trans hk) x hx) hx
  have hp : 2^k * L * W ≤ 2^J * L * W := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) hL) hwjet.1
  rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (i := k) ((hu.contDiffAt (hO.mem_nhds hx)).of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  calc
    _ = (1/2 : ℝ) * ((δ : ℝ)^k * ‖iteratedFDeriv ℝ k u x‖) := by ring
    _ ≤ (1/2 : ℝ) * (2^J * L * W) :=
      mul_le_mul_of_nonneg_left (hpaid.trans hp) (by norm_num)
    _ = halfCoefficientJetBudget J a M W := by unfold halfCoefficientJetBudget; dsimp only [L]; ring

end CriticalEmbedding.NewBatch09
