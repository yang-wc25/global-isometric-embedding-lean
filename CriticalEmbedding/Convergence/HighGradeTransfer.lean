import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.SmoothedCorrectionPair

/-! High-order transfer on an attained prolongation, TeX 3616–3634. -/

noncomputable section
open Manifold Bundle Set MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) highGradeChartSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

/-- Both actual width ratios are small at every high Leibniz order. -/
theorem highGrade_width_ratios {h A B ε : ℝ} {M : ℕ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 0 ≤ ε) (gap : 5000 < (A-B-ε)*(M:ℝ)) (j : ℕ) (hj : M ≤ j) :
    (h^A / h^B)^j ≤ h^(65/32+1/64 : ℝ) ∧
      (h^A / (h^B*h^ε))^j ≤ h^(65/32+1/64 : ℝ) := by
  have g0 : 0 ≤ A-B-ε := by
    by_contra! neg
    linarith only [gap, mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg M : 0 ≤ (M:ℝ))]
  have bound (Z : ℝ) (hZ : A-B-ε ≤ Z) : (h^Z)^j ≤ h^(65/32+1/64 : ℝ) := by
    rw [← Real.rpow_natCast (h^Z) j, ← Real.rpow_mul hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    have larger : (A-B-ε)*(M:ℝ) ≤ Z*(j:ℝ) :=
      mul_le_mul hZ (by exact_mod_cast hj) (Nat.cast_nonneg _) (g0.trans hZ)
    linarith only [gap, larger]
  rw [← Real.rpow_add hh B ε, ← Real.rpow_sub hh A B, ← Real.rpow_sub hh A (B+ε)]
  exact ⟨bound _ (by linarith only [hε]), bound _ (by linarith only [])⟩

private theorem change_jet_width {u v T C : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (j : ℕ)
    (ht : u^j*T ≤ C) : v^j*T ≤ (v/u)^j*C := by
  calc
    v^j*T = (v/u)^j*(u^j*T) := by rw [div_pow]; field_simp [hu.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (pow_nonneg (div_nonneg hv hu.le) _)

private theorem lowGrade_width_moment {h u v ε L : ℝ} {M j : ℕ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (ratio : v/u ≤ h^ε) (grade : 4.88 ≤ ε*(M:ℝ)) (hj : j ≤ M) :
    L*u^2*(v/u)^j*h^(ε*((M+2-j:ℕ):ℝ)) ≤ L*h^(65/32+1/64 : ℝ) := by
  have mom := widthRatio_moment_le hh (div_nonneg hv hu.le) ratio j (M+2) (by omega)
  have price : L*u^2 ≤ L := mul_le_of_le_one_right hL (pow_le_one₀ hu.le hu1)
  have hp : h^(ε*((M+2:ℕ):ℝ)) ≤ h^(65/32+1/64 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    push_cast
    nlinarith only [grade, hε]
  calc
    _ = (L*u^2)*((v/u)^j*h^(ε*((M+2-j:ℕ):ℝ))) := by ring
    _ ≤ L*h^(ε*((M+2:ℕ):ℝ)) := mul_le_mul price mom (by positivity) hL
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hL

private theorem weighted_sub_jet {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P Q : X → Z) (x : X) (k : ℕ)
    (hP : ContDiffAt ℝ k P x) (hQ : ContDiffAt ℝ k Q x) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v^j * ‖iteratedFDeriv ℝ k (P-Q) x‖ ≤ v^j*‖iteratedFDeriv ℝ k P x‖ +
      v^j*‖iteratedFDeriv ℝ k Q x‖ := by
  rw [iteratedFDeriv_sub_apply hP hQ, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hv j)

/-- Low derivatives of this difference use its moments. Higher derivatives
use the separate incoming position and the same smoothed representative. -/
theorem highGrade_displacement_table {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (W S : X → Z) (x : X)
    (hW : ContDiffAt ℝ ∞ W x) (hS : ContDiffAt ℝ ∞ S x)
    {h A B ε L P Q : ℝ} {M k : ℕ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ratio : h^A/h^B ≤ h^ε) (hu1 : h^B ≤ 1)
    (grade : 4.88 ≤ ε*(M:ℝ)) (gap : 5000 < (A-B-ε)*(M:ℝ)) :
    let u := h^B
    let v := h^A
    let b := u*h^ε
    (∀ j ≤ k, j ≤ M → v^j*‖iteratedFDeriv ℝ (j+1) (W-S) x‖ ≤
      L*u^2*(v/u)^j*h^(ε*((M+2-j:ℕ):ℝ))) →
    (∀ j ≤ k, M < j → u^j*‖iteratedFDeriv ℝ (j+1) W x‖ ≤ P) →
    (∀ j ≤ k, M < j → b^j*‖iteratedFDeriv ℝ (j+1) S x‖ ≤ Q) →
    ∀ j ≤ k, v^j*‖iteratedFDeriv ℝ (j+1) (W-S) x‖ ≤
      (L+P+Q)*h^(65/32+1/64 : ℝ) := by
  intro u v b low raw smoothed j hj
  have hu : 0 < u := Real.rpow_pos_of_pos hh _
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hb : 0 < b := mul_pos hu (Real.rpow_pos_of_pos hh _)
  have ht := Real.rpow_nonneg hh.le (65/32+1/64 : ℝ)
  by_cases hM : j ≤ M
  · exact ((low j hj hM).trans
      (lowGrade_width_moment hh hh1 hu hu1 hv.le hε hL ratio grade hM)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hP,hQ]) ht)
  · have hi : M < j := by omega
    obtain ⟨ra, rb⟩ := highGrade_width_ratios hh hh1 hε gap j hi.le
    have one := (change_jet_width hu hv.le j (raw j hj hi)).trans (mul_le_mul_of_nonneg_right ra hP)
    have two := (change_jet_width hb hv.le j (smoothed j hj hi)).trans (mul_le_mul_of_nonneg_right rb hQ)
    apply (weighted_sub_jet W S x (j+1) (hW.of_le (by simp)) (hS.of_le (by simp)) j hv.le).trans
    apply (add_le_add one two).trans
    calc
      _ = (P+Q)*h^(65/32+1/64 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL]) ht

/-- Price H minus h times the smoothed tensor. The incoming table is for
H itself at u. Only the smoothed term uses h ≤ 1. -/
theorem highGrade_tensor_discrepancy {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (H D S : X → Z) (x : X) {M k : ℕ}
    {h A B ε CH CD : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 0 ≤ ε) (hCH : 0 ≤ CH) (hCD : 0 ≤ CD) (hk : M < k)
    (gap : 5000 < (A-B-ε)*(M:ℝ))
    (hD : ContDiffAt ℝ k D x) (hS : ContDiffAt ℝ k S x) (same : H =ᶠ[𝓝 x] h • D) :
    let u := h^B
    let v := h^A
    let b := u*h^ε
    u^k*‖iteratedFDeriv ℝ k H x‖ ≤ CH →
    b^k*‖iteratedFDeriv ℝ k S x‖ ≤ CD →
    h*(v^k*‖iteratedFDeriv ℝ k (D-S) x‖) ≤ (CH+CD)*h^(65/32+1/64 : ℝ) := by
  intro u v b history smoothed
  have hu : 0 < u := Real.rpow_pos_of_pos hh _
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hb : 0 < b := mul_pos hu (Real.rpow_pos_of_pos hh _)
  obtain ⟨ra, rb⟩ := highGrade_width_ratios hh hh1 hε gap k hk.le
  have hist := (change_jet_width hu hv.le k history).trans (mul_le_mul_of_nonneg_right ra hCH)
  have sm := (change_jet_width hb hv.le k smoothed).trans (mul_le_mul_of_nonneg_right rb hCD)
  have pay := (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hv.le k) (norm_nonneg _)) hh1).trans sm
  have eq : ‖iteratedFDeriv ℝ k H x‖ = h*‖iteratedFDeriv ℝ k D x‖ := by
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply hD,
      norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  rw [eq, mul_left_comm] at hist
  apply (mul_le_mul_of_nonneg_left (weighted_sub_jet D S x k hD hS k hv.le) hh.le).trans
  rw [mul_add]
  exact (add_le_add hist pay).trans_eq (by ring)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Take one attained operation above the moment grade. The original defect,
its smoothed tensor and the comparison share the same map, correction V, atlas,
kernel and width. Only the two incoming high prices may depend on the block
start. The conclusion bounds the full outgoing tensor before division by h^q. -/
theorem actual_smoothed_highGrade_transfer {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (Fstar W V : M → E (criticalDim n))
    (hFstar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
    (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (hV : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ V)
    (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ) (atlas : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hpart : part.IsSubordinate (fun i => (atlas i).source))
    (θ : ι → E n → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (atlas i).target)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (x : E n) (hx : x ∈ e.target) {μ h A B ε CH CD CQ L P Q CV : ℝ}
    {M₀ k m : ℕ} (hμ : μ ≠ 0) (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 0 ≤ ε) (ratio : h^A/h^B ≤ h^ε) (hu1 : h^B ≤ 1)
    (grade : 4.88 ≤ ε*(M₀:ℝ)) (gap : 5000 < (A-B-ε)*(M₀:ℝ)) (hMk : M₀ < k) (hkm : k ≤ m)
    (hCH : 0 ≤ CH) (hCD : 0 ≤ CD) (hCQ : 0 ≤ CQ)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hCV : 0 ≤ CV) :
    let F := Fstar+μ•W
    let u := h^B
    let v := h^A
    let b := u*h^ε
    let pair := smoothedCorrectionPair M₀ b part atlas θ W D
    let S := pair.1
    let Sbar := pair.2
    let Fs := Fstar+μ•S
    (∀ p, (μ^2)⁻¹ • originalResidual g F p = h • D.val p) →
    u^k*‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) x‖ ≤ CH →
    b^k*‖iteratedFDeriv ℝ k (chartTensorField e Sbar.val) x‖ ≤ CD →
    v^k*‖iteratedFDeriv ℝ k (chartTensorField e
      (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Sbar Fs V)) x‖ ≤ CQ*h^(2+1/8 : ℝ) →
    (∀ j ≤ k, j ≤ M₀ → v^j*‖iteratedFDeriv ℝ (j+1) ((W-S) ∘ (e.symm : E n → M)) x‖ ≤
      L*u^2*(v/u)^j*h^(ε*((M₀+2-j:ℕ):ℝ))) →
    (∀ j ≤ k, M₀ < j → u^j*‖iteratedFDeriv ℝ (j+1) (W ∘ (e.symm : E n → M)) x‖ ≤ P) →
    (∀ j ≤ k, M₀ < j → b^j*‖iteratedFDeriv ℝ (j+1) (S ∘ (e.symm : E n → M)) x‖ ≤ Q) →
    (∀ j ≤ k, v^j*‖iteratedFDeriv ℝ (j+1) (V ∘ (e.symm : E n → M)) x‖ ≤ CV*h^(2/5 : ℝ)) →
    v^k*‖iteratedFDeriv ℝ k (chartHistoryTensor g μ (F+μ•V) e) x‖ ≤
      (CH+CD+CQ+2*(2:ℝ)^m*(L+P+Q)*CV)*h^(65/32+1/64 : ℝ) := by
  intro F u v b pair S Sbar Fs hdef history smoothed comp low raw smoothHigh vel
  let τ : ℝ := 65/32+1/64
  have ht : 0 ≤ h^τ := Real.rpow_nonneg hh.le _
  have hu : 0 < u := Real.rpow_pos_of_pos hh _
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hb : 0 < b := mul_pos hu (Real.rpow_pos_of_pos hh _)
  have hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F :=
    hFstar.add (contMDiff_const_rescale W hW μ)
  have hDin := incoming_tensor_total_contMDiff g F hF hh.ne' D hdef
  have spec := smoothedCorrectionPair_spec M₀ b part atlas hatlas hpart θ hθ hc hs W hW D hDin
  have hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ S := spec.2.2.1
  have hSbar := chartTensorField_contDiffOn e he Sbar.val spec.2.2.2
  have hFs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fs :=
    hFstar.add (contMDiff_const_rescale S hS μ)
  have diff : F-Fs = μ • (W-S) := by simp [F, Fs, smul_sub]
  have chartReg {Y : M → E (criticalDim n)} (hY : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Y) :
      ContDiffAt ℝ ∞ (Y ∘ (e.symm : E n → M)) x :=
    (hY.contMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas he hx)).contDiffAt
  have displacement := highGrade_displacement_table (W ∘ (e.symm : E n → M))
    (S ∘ (e.symm : E n → M)) x (chartReg hW) (chartReg hS)
    hh hh1 hε hL hP hQ ratio hu1 grade gap low raw smoothHigh
  have velOne (j : ℕ) (hj : j ≤ k) :
      v^j*‖iteratedFDeriv ℝ (j+1) (V ∘ (e.symm : E n → M)) x‖ ≤ CV :=
    (vel j hj).trans (mul_le_of_le_one_right hCV (Real.rpow_le_one hh.le hh1 (by norm_num)))
  have hnh := e.open_target.mem_nhds hx
  have hhist : ContDiffAt ℝ k (chartHistoryTensor g μ F e) x :=
    ((chartHistoryTensor_contDiffOn g μ F hF e he).contDiffAt hnh).of_le (by simp)
  have hsbar : ContDiffAt ℝ k (chartTensorField e Sbar.val) x := (hSbar.contDiffAt hnh).of_le (by simp)
  have hDk : ContDiffAt ℝ k (chartTensorField e D.val) x :=
    ((chartTensorField_contDiffOn e he D.val hDin).contDiffAt hnh).of_le (by simp)
  have hcomparison : ContDiffAt ℝ k
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Sbar Fs V)) x :=
    ((chartTensorField_comparisonResidual_contDiffOn e he h μ Sbar hSbar Fs V hFs hV).contDiffAt hnh).of_le (by simp)
  have hout := chartHistoryTensor_contDiffOn g μ (F+μ•V) (hF.add (contMDiff_const_rescale V hV μ)) e he
  apply weighted_bilinear_jet_norm_le ((hout.contDiffAt hnh).of_le (by simp)) hv (mul_nonneg (by positivity) ht)
  intro p q
  let d := chartBilinCoefficient e D.val p q
  let s := chartBilinCoefficient e Sbar.val p q
  let H := historyCoefficient g μ F e p q
  have sreg : ContDiffAt ℝ k s x := (hsbar.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have dreg : ContDiffAt ℝ k d x := (hDk.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have same : H =ᶠ[𝓝 x] h • d := by
    apply Filter.eventually_of_mem hnh
    intro z _
    exact congrArg (fun t : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,E n) (e.symm z)) =>
      t (inverseChartTangent e z p) (inverseChartTangent e z q)) (hdef (e.symm z))
  have coefficient {T : E n → ChartForm (E n)} (reg : ContDiffAt ℝ k T x) {a C : ℝ}
      (ha : 0 ≤ a) (paid : a^k*‖iteratedFDeriv ℝ k T x‖ ≤ C) :
      a^k*‖iteratedFDeriv ℝ k (fun z => T z p q) x‖ ≤ C*‖p‖*‖q‖ := by
    apply (mul_le_mul_of_nonneg_left (bilinear_coefficient_jet_norm_le reg p q) (pow_nonneg ha k)).trans
    calc
      _ = (a^k*‖iteratedFDeriv ℝ k T x‖)*‖p‖*‖q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paid (norm_nonneg p)) (norm_nonneg q)
  have tensor := highGrade_tensor_discrepancy H d s x hh hh1 hε
    (mul_nonneg (mul_nonneg hCH (norm_nonneg p)) (norm_nonneg q))
    (mul_nonneg (mul_nonneg hCD (norm_nonneg p)) (norm_nonneg q))
    hMk gap dreg sreg same (coefficient hhist hu.le history) (coefficient hsbar hb.le smoothed)
  have cross := weighted_history_cross_jet e he (W-S) V (hW.sub hS) hV hx p q k hv.le displacement velOne
  have tri := actual_transfer_chart_jet_triangle e he g F Fs (W-S) V hF hFs (hW.sub hS) hV
    h μ hμ diff D Sbar (fun z _ => hdef (e.symm z)) x p q hx k dreg sreg
  rw [abs_of_pos hh] at tri
  have compSmall := (coefficient hcomparison hv.le comp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num [τ] : τ ≤ 2+1/8)) hCQ)
      (norm_nonneg p)) (norm_nonneg q))
  apply (mul_le_mul_of_nonneg_left tri (pow_nonneg hv.le k)).trans
  rw [mul_add, mul_add, mul_left_comm (v^k) h]
  apply (add_le_add (add_le_add tensor compSmall) cross).trans
  calc
    _ = (CH+CD+CQ+2*(2:ℝ)^k*(L+P+Q)*CV)*h^τ*‖p‖*‖q‖ := by ring
    _ ≤ _ := by gcongr; norm_num

#print axioms highGrade_width_ratios
#print axioms highGrade_displacement_table
#print axioms highGrade_tensor_discrepancy
#print axioms actual_smoothed_highGrade_transfer
end CriticalEmbedding.Convergence
end
