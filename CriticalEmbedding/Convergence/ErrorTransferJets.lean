import CriticalEmbedding.Convergence.ErrorTransfer
import CriticalEmbedding.Convergence.Scales
import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport

/-! Derivatives of the actual divided defect after installing the same
increment in the actual and comparison maps (TeX 3520–3569). -/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Smoothing Installation

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Map a fixed coordinate vector into the tangent fiber at the inverse-chart point. -/
def inverseChartTangent (e : OpenPartialHomeomorph M (E n)) (z : E n) :
    E n →L[ℝ] TangentSpace 𝓘(ℝ, E n) (e.symm z) :=
  (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap

/-- Evaluate a covariant tensor on two fixed chart directions along the entire chart. -/
def chartBilinCoefficient (e : OpenPartialHomeomorph M (E n))
    (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) (v w z : E n) : ℝ :=
  T (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w)

section Pairing

variable (e : OpenPartialHomeomorph M (E n))
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
  (P Q : M → E N) (hP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ P)
  (hQ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ Q)

include he hP hQ in
/-- Both tangent casts in a physical Gram coefficient become the derivatives of
the two actual chart representatives through the same inverse chart. -/
theorem metricCrossTerm_chart_eqOn (v w : E n) :
    EqOn (chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ, E n)) P Q) v w)
      (fun z => inner ℝ (fderiv ℝ (P ∘ (e.symm : E n → M)) z v)
        (fderiv ℝ (Q ∘ (e.symm : E n → M)) z w) +
          inner ℝ (fderiv ℝ (Q ∘ (e.symm : E n → M)) z v)
            (fderiv ℝ (P ∘ (e.symm : E n → M)) z w)) e.target := by
  intro z hz
  simp only [fderiv_chart_repr_apply P e he hz (hP.contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply Q e he hz (hQ.contMDiffAt.mdifferentiableAt (by simp))]
  rfl

include he hP in
private theorem chartDirectional_contDiffOn (v : E n) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (P ∘ (e.symm : E n → M)) z v) e.target := by
  have h := (hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  exact (h.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).clm_apply contDiffOn_const

include he hP hQ in
theorem metricCrossTerm_chart_contDiffOn (v w : E n) :
    ContDiffOn ℝ ∞ (chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ, E n)) P Q) v w)
      e.target := by
  have hp := chartDirectional_contDiffOn e he P hP
  have hq := chartDirectional_contDiffOn e he Q hQ
  exact (((hp v).inner ℝ (hq w)).add ((hq v).inner ℝ (hp w))).congr
    (metricCrossTerm_chart_eqOn e he P Q hP hQ v w)

include he hP in
theorem inducedMetric_chart_contDiffOn (v w : E n) :
    ContDiffOn ℝ ∞ (chartBilinCoefficient e (inducedMetric (I := 𝓘(ℝ, E n)) P) v w) e.target := by
  apply ((chartDirectional_contDiffOn e he P hP v).inner ℝ
    (chartDirectional_contDiffOn e he P hP w)).congr
  intro z hz
  simp only [fderiv_chart_repr_apply P e he hz (hP.contMDiffAt.mdifferentiableAt (by simp))]
  rfl

end Pairing

/-- At each differentiated moment order, the outgoing/incoming width ratio
supplies precisely the powers of h lost in the Taylor order. -/
theorem widthRatio_moment_le {t h ε : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hwidth : t ≤ h ^ ε)
    (j k : ℕ) (hjk : j ≤ k) :
    t ^ j * h ^ (ε * ((k - j : ℕ) : ℝ)) ≤ h ^ (ε * (k : ℝ)) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hwidth j)
    (Real.rpow_nonneg hh.le _)).trans_eq
  rw [← Real.rpow_natCast (h ^ ε) j, ← Real.rpow_mul hh.le, ← Real.rpow_add hh,
    Nat.cast_sub hjk]
  congr 1
  ring

/-- The actual operation index supplies the two numerical hypotheses of the
transfer estimate, including the first step with incoming width one and a
switch to the next block. -/
theorem operation_transfer_scales (stage : ℕ → ℕ) (β : ℕ → ℝ)
    (hs : ∀ j, stage (j+1) = stage j ∨ stage (j+1) = stage j + 1)
    (hβ : ∀ r, 0 < β r) (hbudget : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (j : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let a := blockExponent (stage j)
    let A := a + 2 * β (stage j)
    let B := incomingExponent stage β j
    let ε := a / 2048
    0 < h ^ A ∧ 0 < h ^ B ∧ h ^ B ≤ 1 ∧ h ^ A / h ^ B ≤ h ^ ε ∧
      0 ≤ ε ∧ (4.88 : ℝ) ≤ ε * (Checks.outputGrade a : ℝ) := by
  dsimp only
  have hB : 0 ≤ incomingExponent stage β j := by
    cases j with
    | zero => simp [incomingExponent]
    | succ k =>
      change 0 ≤ (blockExponent (stage k) + 2 * β (stage k)) / (65 / 32 : ℝ)
      have := blockExponent_pos (stage k)
      have := hβ (stage k)
      positivity
  have hm := operation_scale_margins stage β hs hβ hbudget j
  have hpositive := blockExponent_pos (stage j)
  refine ⟨Real.rpow_pos_of_pos hh _, Real.rpow_pos_of_pos hh _, Real.rpow_le_one hh.le hh1 hB,
    ?_, by positivity, ?_⟩
  · rw [← Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    linarith only [hm.1, hpositive, hβ (stage j)]
  · linarith only [hm.2.1]

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

section Transfer

variable (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
  (F Fbar Werr V : M → E (criticalDim n))
  (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
  (hFbar : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fbar)
  (hWerr : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Werr)
  (hV : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ V)
  (h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
  (D Dbar : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
  (hdef : ∀ z ∈ e.target, (μ ^ 2)⁻¹ • originalResidual g F (e.symm z) = h • D.val (e.symm z))
  (x v w : E n) (hx : x ∈ e.target) (i : ℕ)
  (hD : ContDiffAt ℝ i (chartBilinCoefficient e D.val v w) x)
  (hDbar : ContDiffAt ℝ i (chartBilinCoefficient e Dbar.val v w) x)

local notation "obs" => fun T => chartBilinCoefficient e T v w
local notation "defect" => obs (fun p => (μ ^ 2)⁻¹ • originalResidual g (F + μ • V) p)
local notation "discrepancy" => obs (D.val - Dbar.val)
local notation "comparison" => obs (comparisonResidual (I := 𝓘(ℝ, E n)) h μ Dbar Fbar V)
local notation "crossTerm" => obs (metricCrossTerm (I := 𝓘(ℝ, E n)) Werr V)

include hF hFbar hWerr hV hμ hdiff hdef in
/-- The chart identity uses the actual updated map and the original prescribed metric. -/
theorem actual_transfer_chart_eqOn :
    EqOn defect (h • discrepancy + comparison - crossTerm) e.target := by
  intro z hz
  have ht := actual_metric_transfer_comparisonResidual F Fbar Werr V hF hFbar hWerr hV h μ hμ hdiff
    (e.symm z) (g.inner (e.symm z)).toLinearMap₁₂ D Dbar (hdef z hz)
  exact congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E n) (e.symm z)) =>
    T (inverseChartTangent e z v) (inverseChartTangent e z w)) ht

include he hF hFbar hWerr hV hμ hdiff hdef hx hD hDbar in
/-- Take i derivatives of the same chart identity. The symmetric tensor carrier
does not carry regularity: the hypotheses request just the two observed
incoming tensor coefficients at the observation point. Comparison and cross
coefficient regularity follow from their actual differential formulas. -/
theorem actual_transfer_chart_jet_triangle :
    ‖iteratedFDeriv ℝ i defect x‖ ≤ |h| * ‖iteratedFDeriv ℝ i discrepancy x‖ +
      ‖iteratedFDeriv ℝ i comparison x‖ + ‖iteratedFDeriv ℝ i crossTerm x‖ := by
  have hnh := e.open_target.mem_nhds hx
  have hd : ContDiffAt ℝ i discrepancy x := hD.sub hDbar
  have hc : ContDiffAt ℝ i crossTerm x :=
    ((metricCrossTerm_chart_contDiffOn e he Werr V hWerr hV v w).contDiffAt hnh).of_le (by simp)
  have hl : ContDiffAt ℝ i (obs (metricCrossTerm (I := 𝓘(ℝ, E n)) Fbar V)) x :=
    ((metricCrossTerm_chart_contDiffOn e he Fbar V hFbar hV v w).contDiffAt hnh).of_le (by simp)
  have hgV : ContDiffAt ℝ i (obs (inducedMetric (I := 𝓘(ℝ, E n)) V)) x :=
    ((inducedMetric_chart_contDiffOn e he V hV v w).contDiffAt hnh).of_le (by simp)
  have hr : ContDiffAt ℝ i comparison x :=
    ((hDbar.const_smul h).sub (hl.const_smul μ⁻¹)).sub hgV
  have hscalar : ContDiffAt ℝ i (h • discrepancy) x := hd.const_smul h
  have hsum : ContDiffAt ℝ i (h • discrepancy + comparison) x := hscalar.add hr
  have heq := actual_transfer_chart_eqOn e g F Fbar Werr V hF hFbar hWerr hV h μ hμ hdiff
    D Dbar hdef v w
  have hloc : defect =ᶠ[𝓝 x] h • discrepancy + comparison - crossTerm :=
    Filter.eventually_of_mem hnh heq
  rw [(hloc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_sub_apply hsum hc,
    iteratedFDeriv_add_apply hscalar hr, iteratedFDeriv_const_smul_apply hd]
  apply (norm_sub_le _ _).trans
  apply (fun t => add_le_add t le_rfl)
  simpa only [norm_smul, Real.norm_eq_abs] using
    norm_add_le (h • iteratedFDeriv ℝ i discrepancy x) (iteratedFDeriv ℝ i comparison x)

include he hF hFbar hWerr hV hμ hdiff hdef hx hD hDbar in
/-- The differentiated transfer bound in a maximal-atlas chart, with the full
binomial sum of derivatives of Werr and V evaluated at exactly the same point. -/
theorem actual_transfer_chart_jet_le :
    ‖iteratedFDeriv ℝ i defect x‖ ≤ |h| * ‖iteratedFDeriv ℝ i discrepancy x‖ +
      ‖iteratedFDeriv ℝ i comparison x‖ +
      2 * (‖v‖ * ‖w‖) * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ (j + 1) (Werr ∘ (e.symm : E n → M)) x‖ *
        ‖iteratedFDeriv ℝ (i - j + 1) (V ∘ (e.symm : E n → M)) x‖ := by
  apply (actual_transfer_chart_jet_triangle e he g F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff D Dbar hdef x v w hx i hD hDbar).trans
  exact add_le_add le_rfl (metricCrossTerm_chart_jet_le e he Werr V hWerr hV x v w hx i)

include he hF hFbar hWerr hV hμ hdiff hdef hx hD hDbar in
/-- Weighted form of the true transfer estimate for consumer bounds on the
discrepancy, comparison, and two actual map jets. Only derivative budgets
through i+1 are used and the combinatorial cost is explicit. -/
theorem actual_transfer_chart_weighted_jet_le {a C R A B : ℝ} (ha : 0 ≤ a)
    (hC : a ^ i * ‖iteratedFDeriv ℝ i discrepancy x‖ ≤ C)
    (hR : a ^ i * ‖iteratedFDeriv ℝ i comparison x‖ ≤ R)
    (hA : ∀ j ≤ i, a ^ j *
      ‖iteratedFDeriv ℝ (j + 1) (Werr ∘ (e.symm : E n → M)) x‖ ≤ A)
    (hB : ∀ j ≤ i, a ^ j *
      ‖iteratedFDeriv ℝ (j + 1) (V ∘ (e.symm : E n → M)) x‖ ≤ B) :
    a ^ i * ‖iteratedFDeriv ℝ i defect x‖ ≤
      |h| * C + R + 2 * (‖v‖ * ‖w‖) * (2 : ℝ)^i * A * B := by
  let P := Werr ∘ (e.symm : E n → M)
  let Q := V ∘ (e.symm : E n → M)
  have hc := contMDiffOn_symm_of_mem_maximalAtlas he
  have hP : ContDiffOn ℝ ∞ P e.target := (hWerr.comp_contMDiffOn hc).contDiffOn
  have hQ : ContDiffOn ℝ ∞ Q e.target := (hV.comp_contMDiffOn hc).contDiffOn
  have hEq := metricCrossTerm_chart_eqOn e he Werr V hWerr hV v w
  have hnear := Filter.eventually_of_mem (e.open_target.mem_nhds hx) hEq
  have hjet := (Filter.EventuallyEq.iteratedFDeriv ℝ hnear i).eq_of_nhds
  have hcross : a ^ i * ‖iteratedFDeriv ℝ i crossTerm x‖ ≤
      2 * (‖v‖ * ‖w‖) * (2 : ℝ)^i * A * B := by
    rw [hjet]
    exact weighted_crossGram_jet_le e.open_target hx P Q hP hQ v w i ha hA hB
  have ht := actual_transfer_chart_jet_triangle e he g F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff D Dbar hdef x v w hx i hD hDbar
  apply (mul_le_mul_of_nonneg_left ht (pow_nonneg ha i)).trans
  rw [mul_add, mul_add, mul_left_comm (a^i) |h|]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hC (abs_nonneg h)) hR) hcross

include he hF hFbar hWerr hV hμ hdiff hdef hx hD hDbar in
/-- Single operation, TeX 3546–3569. The Taylor remainders at their original
orders and the velocity and comparison bounds from the same finite correction
give the improved defect before division by the next amplitude. Its multiplier
uses only the four input budgets, the fixed chart directions and the grade m. -/
theorem actual_transfer_chart_contraction {a u ε C R A B : ℝ} (m : ℕ) (him : i ≤ m)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hwidth : a / u ≤ h ^ ε) (hε : 0 ≤ ε) (hgrade : 4.88 ≤ ε * (m : ℝ))
    (hC0 : 0 ≤ C) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC : a ^ i * ‖iteratedFDeriv ℝ i discrepancy x‖ ≤
      C * (a/u)^i * h^(ε * ((m-i : ℕ) : ℝ)))
    (hR : a ^ i * ‖iteratedFDeriv ℝ i comparison x‖ ≤ R * h^(2+1/8 : ℝ))
    (hA : ∀ j ≤ i, a ^ j *
      ‖iteratedFDeriv ℝ (j+1) (Werr ∘ (e.symm : E n → M)) x‖ ≤
      A * u^2 * (a/u)^j * h^(ε * ((m+2-j : ℕ) : ℝ)))
    (hB : ∀ j ≤ i, a ^ j *
      ‖iteratedFDeriv ℝ (j+1) (V ∘ (e.symm : E n → M)) x‖ ≤ B * h^(2/5 : ℝ)) :
    a ^ i * ‖iteratedFDeriv ℝ i defect x‖ ≤
      (C + R + 2 * (‖v‖ * ‖w‖) * (2:ℝ)^m * A * B) * h ^ (65/32 + 1/64 : ℝ) := by
  let τ : ℝ := 65/32+1/64
  have hratio := widthRatio_moment_le hh (div_nonneg ha hu.le) hwidth
  have hCe : a ^ i * ‖iteratedFDeriv ℝ i discrepancy x‖ ≤ C * h^(ε*(m:ℝ)) := by
    apply hC.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hratio i m him) hC0
  have hAe (j : ℕ) (hj : j ≤ i) : a ^ j *
      ‖iteratedFDeriv ℝ (j+1) (Werr ∘ (e.symm : E n → M)) x‖ ≤ A * h^(ε*((m+2:ℕ):ℝ)) := by
    apply (hA j hj).trans
    calc
      _ = (A*u^2) * ((a/u)^j * h^(ε*((m+2-j:ℕ):ℝ))) := by ring
      _ ≤ (A*u^2) * h^(ε*((m+2:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left (hratio j (m+2) (by omega)) (by positivity)
      _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right hA0 (pow_le_one₀ hu.le hu1)
  have ht := actual_transfer_chart_weighted_jet_le e he g F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff D Dbar hdef x v w hx i hD hDbar ha hCe hR hAe hB
  let crossCost : ℝ := 2 * (‖v‖ * ‖w‖) * (2 : ℝ)^i * A * B
  have cost0 : 0 ≤ crossCost := by dsimp [crossCost]; positivity
  have hsmall (p : ℝ) (hp : τ ≤ p) : h^p ≤ h^τ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 hp
  have dsmall := hsmall (1 + ε*(m:ℝ)) (by dsimp [τ]; linarith only [hgrade])
  have rsmall := hsmall (2+1/8) (by norm_num [τ])
  have esmall := hsmall (ε*((m+2:ℕ):ℝ)+2/5) (by
    push_cast
    dsimp [τ]
    nlinarith only [hε, hgrade])
  rw [abs_of_pos hh] at ht
  apply ht.trans
  calc
    _ = C * h^(1+ε*(m:ℝ)) + R * h^(2+1/8:ℝ) + crossCost * h^(ε*((m+2:ℕ):ℝ)+2/5) := by
      simp only [Real.rpow_add hh, Real.rpow_one, crossCost]
      ring
    _ ≤ C * h^τ + R * h^τ + crossCost * h^τ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left dsmall hC0)
        (mul_le_mul_of_nonneg_left rsmall hR0)) (mul_le_mul_of_nonneg_left esmall cost0)
    _ = (C + R + crossCost) * h^τ := by ring
    _ ≤ _ := by
      dsimp [crossCost, τ]
      gcongr
      norm_num

end Transfer

#print axioms metricCrossTerm_chart_eqOn
#print axioms metricCrossTerm_chart_contDiffOn
#print axioms inducedMetric_chart_contDiffOn
#print axioms actual_transfer_chart_eqOn
#print axioms actual_transfer_chart_jet_triangle
#print axioms actual_transfer_chart_jet_le
#print axioms actual_transfer_chart_weighted_jet_le
#print axioms actual_transfer_chart_contraction
#print axioms inverseChartTangent
#print axioms chartBilinCoefficient
#print axioms chartDirectional_contDiffOn
#print axioms widthRatio_moment_le
#print axioms operation_transfer_scales

end CriticalEmbedding.Convergence
