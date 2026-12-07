import CriticalEmbedding.ThirdBatch07.MixedGramTensor
import CriticalEmbedding.ThirdBatch07.StrongDonorGram
import CriticalEmbedding.Installation.TangentGramJets

/-! # The complete bilinear form of the terminal quadratic remainder

Both true linear pairings with the old chart and the self-Gram of the main
packet stay explicit. The three remaining forms use the same positions.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor
variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

set_option synthInstance.maxHeartbeats 100000

private theorem column_budget {J : ℕ} {O S : Set D} {f : D → V} {R t : ℝ}
    (ht : t ≤ 1) (hR : 0 ≤ R) (hf : ContDiffOn ℝ (J+1 : ℕ) f O)
    (hzero : ∀ x ∈ S, ‖f x‖ ≤ R) (hpos : positiveJets J S f (t*R)) :
    JetBudget (J+1) nativeScale O S f R := by
  refine ⟨hf, hR, ?_⟩
  intro j hj x hx
  cases j with
  | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hzero x hx
  | succ k =>
    simp only [one_pow, one_mul]
    exact (hpos.2 k (by omega) x hx).trans (mul_le_of_le_one_left hR ht)

private theorem packet_budget {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V) (A P : ι → ℝ)
    (ha : ∀ i ∈ s, JetBudget J nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, JetBudget J nativeScale O S (U i) (P i)) :
    JetBudget J nativeScale O S (packetPosition s a U) (2^J * ∑ i ∈ s, A i * P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : packetPosition (∅ : Finset ι) a U = (0 : D → V) := by
      funext x
      simp [packetPosition]
    rw [hzero, Finset.sum_empty, mul_zero]
    exact ⟨contDiffOn_const, le_rfl, fun j _ x _ => by simp⟩
  | @insert i s his ih =>
    have hi : i ∈ insert i s := Finset.mem_insert_self _ _
    have rest := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
      (fun k hk => hU k (Finset.mem_insert_of_mem hk))
    have row := JetBudget.smul hO hSO (ha i hi) (hU i hi)
    have eq : packetPosition (insert i s) a U = rowPosition (a i) (U i) + packetPosition s a U := by
      funext x
      simp only [packetPosition, Finset.sum_insert his, Pi.add_apply]
    rw [eq, Finset.sum_insert his, mul_add]
    exact JetBudget.add hO hSO (JetBudget.le row (le_of_eq (mul_assoc _ _ _))) rest

private abbrev asForm : (D →L[ℝ] D) →L[ℝ] Form := ContinuousLinearMap.toSesqForm

private theorem asForm_jets {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f : D → D →L[ℝ] D} {K : ℝ} (hf : JetBudget J nativeScale O S f K) :
    JetBudget J nativeScale O S (asForm ∘ f) K := by
  have hL : ‖(asForm : (D →L[ℝ] D) →L[ℝ] Form)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact ContinuousLinearMap.toSesqForm_apply_norm_le
  refine ⟨asForm.contDiff.comp_contDiffOn hf.1, hf.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := asForm.norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  have hb := h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  simpa only [one_pow, one_mul] using hb.trans (by simpa [nativeScale] using hf.2.2 j hj x hx)

private theorem gram_smooth {J : ℕ} {O : Set D} (hO : IsOpen O)
    (Y : D → V) (hY : ContDiffOn ℝ (J+1 : ℕ) Y O) : ContDiffOn ℝ J (gramOperator Y) O := by
  have hd : ContDiffOn ℝ J (fderiv ℝ Y) O := hY.fderiv_of_isOpen hO (by simp)
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)
  exact (adj.contDiff.comp_contDiffOn hd).clm_comp hd

private theorem transfer_budget {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → Form} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ x ∈ O, f x = g x) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj x hx
  have near : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy using he y hy
  rw [(near.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

/-- The actual divided terminal quadratic discrepancy as a native bilinear
form, with a separate leading allowance for the undifferentiated donor columns. -/
theorem terminal_quadratic_divided_tensor_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (Vd : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ) (old tangent : D → V)
    (μ C t Lt : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hC : 1 ≤ C)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hold : DifferentiableOn ℝ old O)
    (htangent : JetBudget (J+1) nativeScale O S tangent Lt)
    (ha : ∀ i ∈ I, JetBudget (J+1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (U i) O)
    (bU : ∀ i ∈ I, WeightedJetBound J nativeScale S (U i) (P i))
    (dU : ∀ i ∈ I, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hV : ∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O)
    (bV : ∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1)
    (hQ : ∀ j ∈ L, 0 ≤ Q j)
    (dV : ∀ j ∈ L, positiveJets J S (Vd j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ I, ∀ j ∈ L,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (Vd j x) = 0) :
    let main := μ • packetPosition I a U
    let strong := (μ/(2*C)) • packetPosition L b Vd
    let Z := main + strong + μ^2 • tangent
    let G := fun (Y : D → V) (x : D) => nativeChartGramForm (fderiv ℝ Y x)
    let oldMixed := fun (x : D) =>
      ((ContinuousLinearMap.toSesqForm (fderiv ℝ Z x)).comp (fderiv ℝ old x) : Form) +
      ((ContinuousLinearMap.toSesqForm (fderiv ℝ old x)).comp (fderiv ℝ Z x) : Form)
    let H := (2:ℝ)^J
    let H₁ := (2:ℝ)^(J+1)
    let Am := ∑ i ∈ I, A i * P i
    let B₀ := ∑ j ∈ L, B j
    let B₁ := ∑ j ∈ L, B j * Q j
    let Dp := B₀+B₁
    JetBudget J nativeScale O S
      (fun x => (μ^2)⁻¹ • (G (old+Z) x - G old x - oldMixed x - G main x))
      (H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
        μ*H*(2*(H₁*(Am+Dp/2))*Lt + Lt^2)) := by
  classical
  intro main strong Z G oldMixed H H₁ Am B₀ B₁ Dp
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have mainValue (i : ι) (hi : i ∈ I) (x : D) (hx : x ∈ S) : ‖U i x‖ ≤ P i := by
    have h := (bU i hi).2 0 (Nat.zero_le J) x hx
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
  have mainCols (i : ι) (hi : i ∈ I) : JetBudget (J+1) nativeScale O S (U i) (P i) :=
    column_budget ht₁ (bU i hi).1 (hU i hi) (mainValue i hi) (dU i hi)
  have donorPos (j : κ) (hj : j ∈ L) : positiveJets J S (Vd j) (t*(1+Q j)) := by
    have inc : t * Q j ≤ t * (1+Q j) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht
    exact ⟨(dV j hj).1.trans inc, fun k hk x hx => ((dV j hj).2 k hk x hx).trans inc⟩
  have donorCols (j : κ) (hj : j ∈ L) := column_budget ht₁ (add_nonneg zero_le_one (hQ j hj)) (hV j hj)
    (fun x hx => (bV j hj x hx).trans (le_add_of_nonneg_right (hQ j hj))) (donorPos j hj)
  have donorGrade (j : κ) (hj : j ∈ L) : WeightedJetBound J nativeScale S (Vd j) (1+Q j) :=
    ⟨(donorCols j hj).2.1, fun k hk => (donorCols j hj).2.2 k (by omega)⟩
  have priceSum : (∑ j ∈ L, B j * (1+Q j)) = Dp := by
    simp [Dp, B₀, B₁, mul_add, Finset.sum_add_distrib]
  let M := packetPosition I a U
  let DpMap := packetPosition L b Vd
  let X := M + (1/(2*C)) • DpMap
  let Ax := H₁*(Am+Dp/2)
  have mainBudget : JetBudget (J+1) nativeScale O S M (H₁*Am) :=
    packet_budget hO hSO I a U A P ha mainCols
  have donorBudget : JetBudget (J+1) nativeScale O S DpMap (H₁*Dp) := by
    rw [← priceSum]
    exact packet_budget hO hSO L b Vd B (fun j => 1+Q j) hb donorCols
  have smaller : 1/(2*C) ≤ (1:ℝ)/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have xBudget : JetBudget (J+1) nativeScale O S X Ax := by
    apply JetBudget.le (JetBudget.add hO hSO mainBudget (JetBudget.const_smul hO hSO (1/(2*C)) donorBudget))
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/(2*C))]
    calc
      _ ≤ H₁*Am + 1/2*(H₁*Dp) := add_le_add le_rfl (mul_le_mul_of_nonneg_right smaller donorBudget.2.1)
      _ = Ax := by dsimp only [Ax]; ring
  have mixed := MixedGramTensor.packet_gram_cross_divided_tensor_jets J O S hO hSO I L a U b Vd
    A P B (fun j => 1+Q j) μ C t hμ.ne' hCpos ht ha hU bU dU hb hV donorGrade donorPos horth
  rw [priceSum] at mixed
  have donor := StrongDonorGram.strong_gramOperator_divided_slow_column_jets J O S hO hSO L b Vd
    B Q μ C t hμ hC ht ht₁ hb hV bV hQ dV
  have tanRaw := TangentGramJets.dividedChange_native_jets J O S hO hSO X tangent Ax Lt μ hμ hμ₁
    xBudget.1 htangent.1 xBudget.2 htangent.2
  have base := xBudget.1.const_smul μ
  have after := base.add (htangent.1.const_smul (μ^2))
  have tangentJets : JetBudget J nativeScale O S (TangentGramJets.dividedChange X tangent μ)
      (μ*(H*(2*Ax*Lt+Lt^2))) :=
    ⟨((gram_smooth hO _ after).sub (gram_smooth hO _ base)).const_smul ((μ^2)⁻¹), tanRaw⟩
  have full := JetBudget.add hO hSO (JetBudget.add hO hSO mixed (asForm_jets hO hSO donor))
    (asForm_jets hO hSO tangentJets)
  have hH : 0 ≤ H := pow_nonneg (by norm_num) _
  have hAm : 0 ≤ Am := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi).2.1 (bU i hi).1
  have hDp : 0 ≤ Dp := add_nonneg (Finset.sum_nonneg fun j hj => (hb j hj).2.1)
    (Finset.sum_nonneg fun j hj => mul_nonneg (hb j hj).2.1 (hQ j hj))
  have hratio : (2*t+t^2)/C ≤ 3*t := by
    apply (div_le_self (by positivity) hC).trans
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have priced :
      H^3*Am*Dp*(2*t+t^2)/C + (H^3*B₀^2/C^2 + t*H^3*(2*B₀*B₁+B₁^2)) +
        μ*(H*(2*Ax*Lt+Lt^2)) ≤
      H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp+2*B₀*B₁+B₁^2) + μ*H*(2*Ax*Lt+Lt^2) := by
    have hc := mul_le_mul_of_nonneg_left hratio (show 0 ≤ H^3*Am*Dp by positivity)
    rw [mul_div_assoc]
    linarith only [hc]
  apply transfer_budget hO hSO (JetBudget.le full priced)
  intro x hx
  have mainStrong : main+strong = μ • X := by
    change μ • M + (μ/(2*C)) • DpMap = μ • (M + (1/(2*C)) • DpMap)
    rw [smul_add, smul_smul, show μ * (1/(2*C)) = μ/(2*C) by ring]
  have hz : ContDiffOn ℝ (J+1 : ℕ) Z O :=
    ((mainBudget.1.const_smul μ).add (donorBudget.1.const_smul (μ/(2*C)))).add (htangent.1.const_smul (μ^2))
  have dh := hold.differentiableAt (hO.mem_nhds hx)
  have dz := (hz.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have eqMain : G (old+Z) x - G old x - oldMixed x = G Z x := by
    ext v w
    change inner ℝ (fderiv ℝ (old+Z) x v) (fderiv ℝ (old+Z) x w) -
      inner ℝ (fderiv ℝ old x v) (fderiv ℝ old x w) -
      (inner ℝ (fderiv ℝ old x v) (fderiv ℝ Z x w) + inner ℝ (fderiv ℝ Z x v) (fderiv ℝ old x w)) =
      inner ℝ (fderiv ℝ Z x v) (fderiv ℝ Z x w)
    simp only [fderiv_add dh dz, add_apply, inner_add_left, inner_add_right]
    ring
  have gramForm (Y : D → V) : asForm (gramOperator Y x) = G Y x := by
    ext v w
    exact (fderiv ℝ Y x).adjoint_inner_right v (fderiv ℝ Y x w)
  change (μ^2)⁻¹ • (G (old+Z) x - G old x - oldMixed x - G main x) =
    (μ^2)⁻¹ • (G (main+strong) x - G main x - G strong x) +
    asForm ((μ^2)⁻¹ • gramOperator strong x) + asForm (TangentGramJets.dividedChange X tangent μ x)
  rw [eqMain, map_smul, gramForm, TangentGramJets.dividedChange, map_smul, map_sub,
    gramForm, gramForm, ← mainStrong]
  dsimp only [Z]
  module

end CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor
