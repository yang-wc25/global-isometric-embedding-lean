# B05 current repair: stage loss reserve and the actual fourth source

This section supersedes the status statements below. Every new Lean fragment here is **UNCOMPILED**. This commit changes only this owned README. The exact unconditional paper Theorem 1, `CriticalEmbedding.PrescribedMetricTarget`, the complete native build, and the final independent axiom audit remain **OPEN**.

## Current native dependency: four remaining StableHeld diagnostics

The shared request [7529932627](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529932627) at `2bbd23b215708e4581865efdb826f9d6b0f2d7e0` returned [FAIL 7530033661](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7530033661): lake exit 1 after 170.57 seconds, total 213.41 seconds. The complete [raw log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/247e8b4d86c364cdc1444d08ed000467c912a9f1/runs/20261208-201722-c7529932627/build.log) was read: Git blob `97f40e9eecdff223520cf82d3b7d870545ddf37e`, 2322604 characters. NativeStableHeld is now source blob `d06480b6469ad863ff93417031a86ad61abb3c16`; its old eight-part repair has been superseded by the owner's source. Four diagnostics remain at lines 53, 62, 160 and 280. The last completed own two-target gate remains the 86 FAIL recorded below; no duplicate own gate is submitted against this known failed ancestor.

The following replacements apply uniquely to that new source. They preserve the public statements and use the canonical continuous-linear-map norms. The in-memory reconstruction has 539 lines and has not been compiled. The actual observed typeclass timeouts are addressed by naming the canonical outer instances, not by changing mathematical structures.

### prod helper proof

```lean
  by
    let pack : ((A →L[ℝ] B) × (A →L[ℝ] C)) →L[ℝ] (A →L[ℝ] B × C) :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := A) (F := B) (G := C) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact ContDiffAt.continuousLinearMap_comp pack (hf.prodMk hg)
```

### precomposition with canonical norm

```lean
  letI : NormedAddCommGroup (DF →L[ℝ] DV) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DF) (F := DV)
  have dual : ContDiffAt ℝ ∞ (pre ∘ H) x :=
    ContDiffAt.continuousLinearMap_comp (𝕜 := ℝ) (f := H) (G := DF →L[ℝ] DV) pre hh
```

### inverse with canonical norm

```lean
  letI : NormedAddCommGroup ((DV × F) →L[ℝ] (V × DF)) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := DV × F) (F := V × DF)
  have sinv : ContDiffAt ℝ ∞
      (fun T : (V × DF) →L[ℝ] (DV × F) => T.inverse) (system (G x) (H x)) :=
    ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse
      (𝕜 := ℝ) (E := V × DF) (F := DV × F) (n := ∞)
      (system_invertible (G x) (H x) pos onto)
  have inv : ContDiffAt ℝ ∞ (fun y => (system (G y) (H y)).inverse) x :=
    ContDiffAt.fun_comp (g := fun T : (V × DF) →L[ℝ] (DV × F) => T.inverse)
      (f := fun y => system (G y) (H y)) x sinv hsys
```

### scalar final reduction

```lean
  have scalar (r : ℝ) : (trivializationAt ℝ (fun _ : M => ℝ) c).linearMapAt ℝ x r = r := by
    rw [Trivialization.linearMapAt_apply, if_pos (show x ∈ (trivializationAt ℝ (fun _ : M => ℝ) c).baseSet from mem_univ x)]
    rfl
```

## A second, repairable failure in the recorded loss budget

Root and the two original proof/audit agents independently checked the actual source definitions and the following algebra. This is a failure of the current **exponent reserve paid by the formal cost table**. It is not a lower bound on the actual fourth tensor, a counterexample to the paper, or a reason to stop formalization.

All five definitions below were read at fixed source `86b6114ec45a3d2c79c619d7f0c5cde3f0f9051c`; the parameter file is still unchanged at reviewed main 2bb.

| Actual source | Git blob | Role |
|---|---|---|
| Convergence/PhysicalSamplingParameterChoice.lean | `1428705052a83306c36761e4550ed015dd4e2f01` | The actual minimum defining eta and beta |
| Convergence/PhysicalPricedGridInputs.lean | `bbec387ba2ffd8b007e7cdc93ca9d72a3b4ce278` | Physical mask losses are zero |
| Convergence/PhysicalPrepaidGridStages.lean | `0f7ff5bd4ff6584077b7038feb37d0b28fe43f02` | Same return book, depth and three-stage inventory |
| Convergence/PhysicalForcingSeedBudget.lean | `e9c694f377d091bba1316a5a95dbf3085c30eb97` | True quadratic, product and return losses |
| Convergence/PhysicalFeedbackWindows.lean | `0c8969e7721e7355a654a8a71cb9d1b277e3c6f9` | Margin and required depth |

Write `a = blockExponent r`, `C = primaryCount.loss`, `A = primary.loss`, and let `Y,Z` be the losses of the same book's second and third velocity lists. With the actual physical masks, the three source losses are `2*A`, `A+Y`, and `F = max(A+Z, 2*Y)`. Thus the total inventory is `K = 9*C + 3*A + Y + F`. The first real return has loss `W0 = m + 2*(L+1) + 2`, and `Y ≥ 2*C + 2*A + W0`. Consequently `4*(L+1) ≤ F`, `2*K ≤ 9*F`, and the actual depth inequality gives `F*margin > 16`, with `margin = (32/10000)*a`.

For the legal parameter-selector instance `n = 100`, the old definition is exactly `eta = min(a/8192, min(margin/804, 1/(320*(1+K))))`. Multiplying each of its three arms by F gives respectively a quantity greater than `5000/8192`, greater than `16/804`, and at least `1/1760`. Hence `F*eta > 1/2000 > a/32`, since `a ≤ 1/32768`. This disproves the required reserve inequality for that old public selector. It does not assert that the true tensor attains its advertised upper cost. With a positive prefactor, reducing h cannot fix a nonpositive exponent in this particular estimate; one must strengthen the earlier parameter choice or improve the actual estimate.

These complete diagnostic candidates unfold the actual book and prove the final real-arithmetic comparison. Their role is historical diagnosis of the old numerator `1`, not a claim about the repaired choice.

```lean
private theorem original_fourth_loss_ratios (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (count : ℝ≥0) (mask : ∀ i, (cost.mask i).loss = 0) :
    let L := nativeGridFeedbackDepth n r
    let bk := prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β basis m L R cost count
    let F := ((quarticGramSeedRate 0 (bk.2 0) (bk.2 1) (bk.2 2) 2).loss:ℝ)
    let K := feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := κ) (ι := ι) (q := q) (M := M) j β basis r m R cost count)
    4*((L:ℝ)+1)≤F ∧ 2*K≤9*F := by
  intro L bk F K
  let A := (cost.primary.loss:ℝ)
  let C := (cost.primaryCount.loss:ℝ)
  let Y := ((bk.2 1).loss:ℝ)
  let Z := ((bk.2 2).loss:ℝ)
  let w := (prepaidGridReturn (κ := κ) (ι := ι) (q := q) (M := M) j β basis (R 0)
    (quarticFeedbackBase m L 0) L (cost.det 0)).2
  have fold (i : Fin 3) : (bk.1 i).loss =
      (quarticGramSeedRate (quarticFeedbackSourceOrder m L i) (bk.2 0) (bk.2 1) (bk.2 2) i).loss := by
    rw [prepaidGridBook_stage (κ := κ) (ι := ι) (q := q) (M := M) j β basis m L R cost count i]
    change (0+(cost.mask i).loss)+max _ _ = _
    simp only [mask,zero_add,max_self]
  have f0 : ((bk.1 0).loss:ℝ)=A+A := by
    rw [fold 0]
    change (((0:ℝ≥0)+cost.primary.loss+cost.primary.loss : ℝ≥0):ℝ) = _
    push_cast
    ring
  have f1 : ((bk.1 1).loss:ℝ)=A+Y := by
    rw [fold 1]
    change ((max (0+cost.primary.loss+(bk.2 1).loss) (0+(bk.2 1).loss+cost.primary.loss) : ℝ≥0):ℝ)=_
    simp only [zero_add,add_comm (bk.2 1).loss cost.primary.loss,max_self] <;> rfl
  have f2 : ((bk.1 2).loss:ℝ)=F := by rw [fold 2] <;> rfl
  have yy : 2*C+(A+A+(w.loss:ℝ)) ≤ Y := by
    have hn : 2*cost.primaryCount.loss+((bk.1 0).loss+w.loss) ≤ (bk.2 1).loss := by
      change _ ≤ max (cost.mean 0).loss
        (0+2*cost.primaryCount.loss+(0+((bk.1 0).loss+w.loss)))
      simpa only [zero_add] using (le_max_right (cost.mean 0).loss
        (2*cost.primaryCount.loss+((bk.1 0).loss+w.loss)))
    have ht : 2*C+(((bk.1 0).loss:ℝ)+(w.loss:ℝ)) ≤ Y := by exact_mod_cast hn
    rwa [f0] at ht
  have FF : Y+Y ≤ F := by
    have hn := (le_max_right
      (max (0+cost.primary.loss+(bk.2 2).loss) (0+(bk.2 2).loss+cost.primary.loss))
      (0+(bk.2 1).loss+(bk.2 1).loss))
    change (((bk.2 1).loss+(bk.2 1).loss:ℝ≥0):ℝ) ≤ _
    exact_mod_cast (by simpa only [zero_add] using hn :
      (bk.2 1).loss+(bk.2 1).loss ≤ (quarticGramSeedRate 0 (bk.2 0) (bk.2 1) (bk.2 2) 2).loss)
  have ww : (w.loss:ℝ) = (m:ℝ)+2*((L:ℝ)+1)+2 := by
    have hh := (prepaidGridReturn_spec (κ := κ) (ι := ι) (q := q) (M := M) j β basis (R 0)
      (quarticFeedbackBase m L 0) L (cost.det 0)).2
    rw [(quarticFeedbackBase_values m L).1] at hh
    exact_mod_cast hh
  let inv := nativeGridParameterLoss (κ := κ) (ι := ι) (q := q) (M := M) j β basis r m R cost count
  have eqK : K=9*C+3*A+Y+F := by
    have nn (i : Fin 3) : 0≤inv i := by
      change 0≤((i.val+2:ℕ):ℝ)*C+((bk.1 i).loss:ℝ)
      dsimp only [C]; positivity
    change (∑ i:Fin 3,max 0 (inv i))=_
    rw [Fin.sum_univ_three,max_eq_right (nn 0),max_eq_right (nn 1),max_eq_right (nn 2)]
    change 2*C+((bk.1 0).loss:ℝ) + (3*C+((bk.1 1).loss:ℝ)) + (4*C+((bk.1 2).loss:ℝ))=_
    rw [f0,f1,f2]
    ring
  have An : 0≤A := cost.primary.loss.property
  have Cn : 0≤C := cost.primaryCount.loss.property
  have wn := w.loss.property
  have mm : 0 ≤ (m:ℝ) := by positivity
  constructor
  · linarith only [yy,FF,ww,An,Cn,mm]
  · linarith only [eqK,yy,FF,wn,An,Cn]
```

```lean
private theorem original_fourth_inventory_at_100 (r : ℕ) {L F K : ℝ} (F1 : 1≤F) (K0 : 0≤K)
    (size : 4*(L+1)≤F) (depth : 4<(L+1)*physicalFeedbackMargin r) (book : 2*K≤9*F) :
    (1/2000:ℝ)<F*min (blockExponent r/8192)
      (min (physicalFeedbackMargin r/804) (1/(320*(1+K)))) := by
  let a := blockExponent r
  have margin : (16:ℝ)<F*physicalFeedbackMargin r := by
    nlinarith only [depth,mul_le_mul_of_nonneg_right size (physicalFeedbackMargin_pos r).le]
  have one : (1/2000:ℝ)<F*(a/8192) := by
    dsimp only [physicalFeedbackMargin] at margin
    dsimp only [a]
    linarith only [margin]
  have two : (1/2000:ℝ)<F*(physicalFeedbackMargin r/804) := by linarith only [margin]
  have three : (1/2000:ℝ)<F*(1/(320*(1+K))) := by
    rw [←mul_div_assoc,mul_one]
    apply (lt_div_iff₀ (by positivity : 0<320*(1+K))).2
    linarith only [F1,book]
  rcases le_total (a/8192) (min (physicalFeedbackMargin r/804) (1/(320*(1+K)))) with h|h
  · rw [show blockExponent r/8192 = a/8192 from rfl,min_eq_left h]; exact one
  · rw [show blockExponent r/8192 = a/8192 from rfl,min_eq_right h]
    rcases le_total (physicalFeedbackMargin r/804) (1/(320*(1+K))) with h'|h'
    · rw [min_eq_left h']; exact two
    · rw [min_eq_right h']; exact three
```

## Minimal first-choice repair, preserving existing parameter interfaces

Change only the last eta arm's numerator from `1` to `blockExponent r`. Keep `feedbackSamplingDenominator = 128*(1+n)*(1+K)`, beta equal to eta divided by that same denominator, the physical depth and the actual inventory unchanged. Existing public specifications retain their statements: the new eta bound implies the old one because `a ≤ 1`. The initial parameter is elected once using this stronger rule; only afterwards is Q elected, and that parameter remains fixed. This supersedes any reading of the historical text that the old, underfunded numerical implementation must remain unchanged.

For the owner of PhysicalSamplingParameterChoice.lean, replace the original eta definition and add its direct projection:

```lean
def feedbackSamplingEta (n r : ℕ) (K : ℝ) : ℝ :=
  min (blockExponent r / 8192)
    (min (physicalFeedbackMargin r / (4 * (1 + 2 * (n : ℝ)))) (blockExponent r / (320 * (1 + K))))

theorem feedbackSamplingEta_block (n r : ℕ) (K : ℝ) :
    feedbackSamplingEta n r K ≤ blockExponent r / (320*(1+K)) :=
  (min_le_right _ _).trans (min_le_right _ _)
```

Retain the complete public `feedbackSamplingEta_spec` signature, replacing only its proof by:

```lean
  refine ⟨lt_min (div_pos (blockExponent_pos r) (by norm_num))
    (lt_min (div_pos (physicalFeedbackMargin_pos r) (by positivity))
      (div_pos (blockExponent_pos r) (by positivity))), min_le_left _ _, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (feedbackSamplingEta_block n r K).trans (div_le_div_of_nonneg_right
      (show blockExponent r ≤ 1 by linarith only [blockExponent_le r])
      (by positivity : 0 ≤ 320*(1+K)))
```

After the original `physicalSamplingParameters_total_fee`, add the stronger stage bound:

```lean
theorem physicalSamplingParameters_stage_total_fee (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    let P := physicalSamplingParameters n r K hK
    K * (P.β + P.η) ≤ blockExponent r / 160 := by
  intro P
  have small : P.β ≤ P.η := (physicalSamplingParameters_separated n r K hK).le
  have paid := (le_div_iff₀ (by positivity : 0 < 320*(1+K))).mp (feedbackSamplingEta_block n r K)
  change P.η*(320*(1+K)) ≤ blockExponent r at paid
  have reduce := mul_le_mul_of_nonneg_left (add_le_add_right small P.η) hK
  nlinarith only [reduce,paid,P.eta_pos]
```

The audit read all 125 Convergence source files at the fixed source. Direct uses of `feedbackSamplingEta` and its eta/beta projection lemmas occur only in PhysicalSamplingParameterChoice within that group. This is not a claim of an exhaustive whole-repository search. The old fee and separation lemmas still use the preserved specifications and ratio; source compatibility elsewhere remains subject to native compilation.

The actual-book consumer below can then be added after the existing reserve theorem in PhysicalPrepaidGridStages. It includes the extra `6*beta` needed when the physical delta is `h^(a+2*beta)`. Its observation order N changes the quadratic coefficient but not this quadratic loss. The claim only concerns the supplied actual book; it does not invent high-derivative receipts for the fields.

```lean
theorem nativeGridFeedbackParameters_fourth_reserve (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (count : ℝ≥0) (N : ℕ) :
    let L := nativeGridFeedbackDepth n r
    let bk := prepaidGridBook (κ := κ) (ι := ι) (q := q) (M := M) j β basis m L R cost count
    let rate := quarticGramSeedRate N (bk.2 0) (bk.2 1) (bk.2 2) 2
    let P := nativeGridFeedbackParameters (κ := κ) (ι := ι) (q := q) (M := M) j β basis r m R cost count
    (rate.loss:ℝ)*(P.β+P.η)+6*P.β < blockExponent r/64 := by
  intro L bk rate P
  let inv := nativeGridParameterLoss (κ := κ) (ι := ι) (q := q) (M := M) j β basis r m R cost count
  let K := feedbackLossTotal Finset.univ inv
  have K0 : 0 ≤ K := feedbackLossTotal_nonneg _ _
  have fold : rate.loss ≤ (bk.1 2).loss := by
    rw [prepaidGridBook_stage (κ := κ) (ι := ι) (q := q) (M := M) j β basis m L R cost count 2]
    change rate.loss ≤ (0+(cost.mask 2).loss)+max rate.loss rate.loss
    rw [zero_add,max_self]
    exact le_add_of_nonneg_left bot_le
  have b : (rate.loss:ℝ) ≤ K := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2:Fin 3)))
    change (rate.loss:ℝ) ≤ (4:ℝ)*(cost.primaryCount.loss:ℝ)+((bk.1 2).loss:ℝ)
    have q : (rate.loss:ℝ) ≤ ((bk.1 2).loss:ℝ) := by exact_mod_cast fold
    linarith only [q,cost.primaryCount.loss.property]
  have f := (mul_le_mul_of_nonneg_right b (add_nonneg P.beta_pos.le P.eta_pos.le)).trans
    (show K*(P.β+P.η) ≤ blockExponent r/160 from physicalSamplingParameters_stage_total_fee n r K K0)
  have width := P.fine_width
  linarith only [f,width,blockExponent_pos r]
```

## The true normalized zero-label source

The paper's old fourth coefficient is built from the same actual X,Y,Z and includes the complete old mean normal. Its neutral coefficient is a phase-label average, not an evaluation at phase zero. The normalization starts at `ell = d1`; the fine fitting scale is `d2`. This was rechecked in [the paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex), the order-four subsection, especially its displayed E40 and A0 bounds.

The next complete candidate belongs immediately after `quarticSourcePrice_pays` in the existing PhysicalForcingSeedBudget scope. It uses the original three full velocity tables and their actual rates. The zero-label table's real component already contains the negative sum of the XZ, ZX and YY terms. No extra minus sign, replacement source, theta-evenness assumption, or altered metric is introduced.

```lean
theorem normalized_fourth_seed_fee
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (ob : OpenPartialHomeomorph M X)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (P₁ P₂ P₃ : ForcingSeedRate) {h e x τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hτ : 0 ≤ τ)
    (ja : FullVelocityJetTable pa ob N ell U Z a) (jb : FullVelocityJetTable pb ob N ell U Z b)
    (jc : FullVelocityJetTable pc ob N ell U Z c)
    (ma : P₁.Pays h (h^x) τ 0 (∑ l,a l)) (mb : P₂.Pays h (h^x) τ 1 (∑ l,b l))
    (mc : P₃.Pays h (h^x) τ 2 (∑ l,c l)) :
    let fee := quarticGramSeedRate N P₁ P₂ P₃ 2
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet N ell U Z (A₀⁻¹ • fun z => (quarticIntegerBinary ka kb kc ob z 0 2).1)
      ((fee.coefficient:ℝ)*h^(e/32-(fee.loss:ℝ)*τ-3*(x-e))) := by
  intro fee A₀
  let price := quarticSourcePrice ka kb kc N a b c 0 2
  have jet := (quarticIntegerBinary_jet ka kb kc ob N ell U Z ho hz a b c 0 2
    ja (fun _ => jb) (fun _ => jc)).1
  have paid := quarticSourcePrice_pays ka kb kc N 2 0 a b c hh h1 (Real.rpow_pos_of_pos hh _) hτ
    ⟨fun l => (ja l).1.budget.2.1,ma⟩ (fun _ => ⟨fun l => (jb l).1.budget.2.1,mb⟩)
    (fun _ => ⟨fun l => (jc l).1.budget.2.1,mc⟩)
  have pos : 0 < A₀ := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hh _) _) (Real.rpow_pos_of_pos hh _)
  have eq : A₀ = h^(e*(-3:ℝ)-(e/32)) := by
    dsimp only [A₀]
    rw [← Real.rpow_mul hh.le,← Real.rpow_add hh] <;> rfl
  apply (ForcingJet.scale ho hz A₀⁻¹ jet).increase
  rw [abs_of_pos (inv_pos.mpr pos)]
  apply (mul_le_mul_of_nonneg_left (show price ≤ fee.value h (h^x) τ 2 from paid.bound)
    (inv_nonneg.mpr pos.le)).trans_eq
  change A₀⁻¹*((fee.coefficient:ℝ)*h^(-(fee.loss:ℝ)*τ)*(h^x)^(-3*(2:ℝ)/2)) = _
  rw [show (-3*(2:ℝ)/2) = -3 by norm_num,eq,←Real.rpow_neg hh.le,←Real.rpow_mul hh.le]
  calc
    _ = (fee.coefficient:ℝ)*(h^(-(e*(-3:ℝ)-e/32))*h^(-(fee.loss:ℝ)*τ)*h^(x*(-3:ℝ))) := by ring
    _ = _ := by rw [←Real.rpow_add hh,←Real.rpow_add hh]; congr 2 <;> ring
```

At `e=a`, `x=a+2*beta` and `tau=beta+eta`, its exponent is exactly `a/32 - F*tau - 6*beta`. The new book reserve makes that exponent greater than `a/64`. For `0<h≤1`, this gives a positive smallness power for the same normalized tensor and hence an amplitude entry into the earlier fixed target ball, once its actual coefficient and chart reader are paid.

This exact zero-label/formal-mean identification belongs after `mixedChartLift` in PhysicalMixedFourierRemainder; it uses the same site, carriers, wavelength and chart:

```lean
theorem mixed_fourth_zero_read (L : Site) (A B C : Weight) (o : ι) (z u v : X) :
    let k := fun T : Weight => T.carriers (L.phase o) (L.wavelength o)
    (quarticIntegerBinary (k A) (k B) (k C) (L.chart o) z 0 2).1 u v =
      (mixedChartLift L A B C 2).formalMean o (L.chart o) u v z := by
  intro k
  let gram (P Q : Weight) := physicalGramCoefficients (k P) (k Q) (L.chart o) z u v
  calc
    _ = (L.forcing A B C 2 o u v z).1 0 :=
      (quarticIntegerBinary_apply (k A) (k B) (k C) (L.chart o) z u v 0 2).1
    _ = _ := by
      change (-(gram A C + gram C A + gram B B)).1 0 =
        -(formalTrigMean (gram A C) + formalTrigMean (gram C A) + formalTrigMean (gram B B))
      simp only [formalTrigMean,Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply]
```

## The remaining same-object high-order obligation

The generic two-band return tariff is insufficient for the late-Q repair: `mixedVelocitySeedRate N depth` has loss N, and `exists_purchasedWord_seed_rate` returns loss `m+2`. Replacing its physical grade by a quantity containing Q would put Q back into K and beta, recreating a circular purchase. This must not be presented as a completed high-order estimate.

The useful existing route is narrower. `PhysicalReturnWordPiece.full_velocity_jets` reads any observation order on an already installed piece. In the genuine old-to-old case the input and output weighted widths coincide, so the factor `(max 1 (v/ell))^N` is 1 and the higher order increases only a finite coefficient. A high accounting record may increase the source seed while keeping every field, phase, wavelength and installed piece fixed. The corresponding same-width proof and actual input construction remain to be connected.

The exact scalar exponent is currently discarded in the common material installation: one purchase produces `W.exponent = D.exponent`, while the public receipt retains only the two-band disjunction. A stronger sibling can return the equality from that same witness and let the existing wrapper forget it. This must be done at the real construction of X,Y,Z; setting an unrelated later `fine` parameter to false is not a proof about the already selected fields. In particular, the existing first-mean construction inspected in Election uses the fine exponent, and its receipt cannot stand in for the old-only pipeline. The actual mean components and all cross terms still require their own high jet bounds.

The existing material-agreement and forcing-chart-transition theorems provide the overlap identity for the same zero-label form. The atlas's existing native-window cover supplies a chart at every point, including the vacuous empty-manifold case. Reconstructing the global tensor with those identities and proving its smoothness from the actual open-set velocity tables remains part of this node. No global smooth frame, orientability, connectedness, nonemptiness, or new geometric oracle is added.

---

# B05 active repair: native stable splitting and fine fourth-order entry

This current section supersedes status statements in the preserved historical text below. All new Lean candidates in this section are **UNCOMPILED**. No foreign module is changed by this README update. The unconditional `CriticalEmbedding.PrescribedMetricTarget`, exact paper Theorem 1, full `lake build`, and final independent axiom audit remain **OPEN**.

## Actual native evidence and the next failed dependency

The own two-target request [7529051763](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529051763) at `74e04c79d0c8123c797bd473cc65e78ede820e4f` returned [FAIL 7529342554](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529342554): `lake build` exit 1, 592.43 seconds, total 632.1 seconds. Its complete [raw log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ab960ea6a962137d4d147ea2b9a7abbecca6463f/runs/20261208-194434-c7529051763/build.log) was read: Git blob `b6a9b141f554a87ae2d8be8f03b2241d19558c95`, 900512 characters. It contains exactly the six previously reported Charts errors. Forty-seven B05 ancestor modules were actually Built, and NativeGammaKernel was Built in 41 seconds; neither fact is acceptance of the requested targets.

After the source repair, own request [7529482768](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529482768) at `86b6114ec45a3d2c79c619d7f0c5cde3f0f9051c` returned [FAIL 7529547505](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529547505): `lake build` exit 1, 67.04 seconds, total 114.64 seconds. The complete [raw log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e4a1897bcd1031782b5b1ca2bba80e9085b26d05/runs/20261208-200045-c7529482768/build.log), Git blob `05b4a385f86fa4722b8411f08f87d825ee475db8`, has 904726 characters. NativeHeldKernelCharts is now actually **Built (29 seconds)**. The only failed module is NativeStableHeld, Git blob `a29feced3bd00d4a8b84d7b724fda118a6ab38d3`. NativeMaterialHom is only **Ran**, NativeMaterialPolynomial is not Built, and both requested independent axiom queries were not executed. Ran, Replayed, Built and query PASS remain distinct.

## Complete minimal NativeStableHeld substitutions for its owner

These eight replacements apply uniquely to the fixed 86 source above, also unchanged at reviewed main `d02fd63bc3bbf951cd71a21b20b6ed9cd8878501`. They preserve every public theorem head and the original metric, kernel, physical interval and chart map. The reconstructed in-memory source has 514 lines, contains no remaining use of the removed private assembly, and has not been compiled. No source change to this foreign file is included here.

### remove unused private assembly (original lines 47–71)

Delete exactly this unused private declaration; its sole former consumer is replaced by the pointwise smooth-system proof below.

### explicit submodule argument (original line 81)

```lean
    apply (Submodule.eq_bot_iff _).mpr
```

### rewrite the first metric argument (original line 126)

```lean
  rw [map_sub G u v] at h
  change 0 < G u (u-v) - G v (u-v) at h
  rw [hu _ zero,hv _ zero,sub_zero] at h
```

### pointwise smooth system (original lines 160–161)

```lean
  have hsys : ContDiffAt ℝ ∞ (fun y => system (G y) (H y)) x := by
    rw [← contDiffWithinAt_univ]
    apply (contDiffWithinAt_clm_apply (𝕜 := ℝ) (n := ∞)
      (f := fun y : X => system (G y) (H y)) (s := Set.univ) (x := x)).mpr
    rintro ⟨v,l⟩
    change ContDiffWithinAt ℝ ∞ (fun y => (G y v + l.comp (H y), H y v)) Set.univ x
    exact ((hg.contDiffWithinAt.clm_apply (contDiffWithinAt_const (c := v))).add
      ((contDiffWithinAt_const (c := l)).clm_comp hh.contDiffWithinAt)).prodMk
      (hh.contDiffWithinAt.clm_apply (contDiffWithinAt_const (c := v)))
```

### same dependent base point (original lines 267–268)

```lean
  let read (p : M) : ℝ := stressMetricCLM g p
    ((trivializationAt S Old c).symmL ℝ p ((NativeStress.coordinateEquiv b).symm u))
    ((trivializationAt S Old c).symmL ℝ p ((NativeStress.coordinateEquiv b).symm v))
  calc
    _ = read ((extChartAt I c).symm (extChartAt I c x)) := rfl
    _ = read x := congrArg read ((extChartAt I c).left_inv hx)
    _ = _ := by simp only [originalStressFrame_apply] <;> rfl
```

### actual scalar trivialization (original lines 279–281)

```lean
  have scalar (a : ℝ) : (trivializationAt ℝ (fun _ : M => ℝ) c).linearMapAt ℝ x a = a := by
    have mem : x ∈ (trivializationAt ℝ (fun _ : M => ℝ) c).baseSet := mem_univ x
    rw [Trivialization.linearMapAt_apply,if_pos mem] <;> rfl
  simpa only [Trivialization.symmL_apply _ hx,scalar] using
    (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
      (ϕ := stressMetricCLM g x) (v := u) (w := v) hx hx (mem_univ x)).symm
```

### fixed frozen composition (original line 437)

```lean
  let liftAt := displayHeldLift b c g D raw z m ρ θ d ds δ C code ε
  have frozenLift : ContDiffAt ℝ ∞ (liftAt ∘ frozen) t₁ :=
    ContDiffAt.comp (f := frozen) (g := liftAt) t₁ hR₀ hfr.contDiffAt
  have frozenRead : ContDiffAt ℝ ∞ (Hchart ∘ frozen) t₁ :=
    ContDiffAt.comp (f := frozen) (g := Hchart) t₁ hH₀ hfr.contDiffAt
  exact stableExtension_smoothAt liftAt (liftAt ∘ frozen) (Hchart ∘ frozen)
    t₁ hR₁ frozenLift frozenRead
```

### fixed original pulse interval (original line 460)

```lean
  let oldR := originalHeldLift (lo := lo) (hi := hi) g D raw z m ρ θ d ds δ C code ε
```

The system proof uses the finite-dimensional `contDiffWithinAt_clm_apply` criterion on the actual vectors `(v,l)`. The submodule theorem takes its submodule as an explicit argument. The metric identity transports one scalar-valued reading along the exact chart inverse equality, and the bundle-coordinate identity explicitly evaluates the trivial scalar-line map. The final two fixes determine the actual frozen functions and pulse interval rather than changing the statement. These are repairs of observed diagnostics; another native gate is still required.

## Fine Taylor order with the original spatial mesh

The previously verified obstruction for the canonical `p = L - 520` still stands: the same priced inventory bounds `(p+1)*β` by `1/160`, so that old order cannot pay the fine-scale fourth-mode exponent. The repair below keeps the original `fixedPrimaryMeshOrder par p`, the same parameter choice and the same sampling object, and raises only the auxiliary Taylor order `Q`. The geometric width is used solely to pay the old spatial-mesh term. The actual fine Taylor ratio remains `d₂/d₁ = h^β`; no `w_geom` estimate is substituted for the normalized fourth-mode start.

The following complete numeric definition and proof are candidates for the existing Election scope immediately before `section RegisteredAddressPairs` (fixed 86 source line 33472). They use the already-present original mesh theorem, original primary entry theorem, and the earlier complete `angular_moment_entry_at` candidate. The constants `Kc`, `Kg`, `Ka` are explicit intermediate fees; this lemma does **not** prove that arbitrary such constants bound the actual fourth tensor.

```lean
def originalFourthSpendAt {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (Q degree : ℕ) (radius Kc Kg Ka tol h : ℝ) : Prop :=
  let a := blockExponent stage
  let p := nativeGridFeedbackDepth n stage-520
  let gain : ℝ := 1/8+3*a+a/32
  let d₁ := Real.sqrt (h^a)
  let d₂ := Real.sqrt (h^(a+2*par.β))
  let step := d₂*h^par.β
  let A₀ := (h^a)^(-3:ℝ)*h^(-(a/32))
  let left := ((d₂/d₁)^(Q+1)+(step/d₂)^(fixedPrimaryMeshOrder par p))*Kg
    +Ka*(radius*h^par.β)^(degree+1)
  let right := Kc*(d₂/d₁)^(Q+1)
  left≤(3*tol/4)*h^gain ∧ right≤(tol/4)*h^gain ∧
    h^2*A₀*(left+right)≤tol*h^(2+1/8:ℝ)

private theorem original_fourth_spend_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (Q degree : ℕ) (radius Kc Kg Ka tol : ℝ) (hr : 0≤radius) (hc : 0≤Kc)
    (hg : 0≤Kg) (ha : 0≤Ka) (ht : 0<tol)
    (gQ : 1/8+3*blockExponent stage+blockExponent stage/32 < ((Q+1:ℕ):ℝ)*par.β)
    (gA : (9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β) :
    ∃ entry>0, entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→originalFourthSpendAt par Q degree radius Kc Kg Ka tol h := by
  let a := blockExponent stage
  let g : ℝ := 1/8+3*a+a/32
  let p := nativeGridFeedbackDepth n stage-520
  have gg : g < (9/8:ℝ) := by dsimp only [g,a]; linarith only [blockExponent_le stage]
  have quarter : 0<tol/4 := by linarith only [ht]
  obtain ⟨b,hb,b1,buyQ⟩ := angular_moment_entry_at (gain:=g) Q zero_le_one
    (hc.trans (le_max_left Kc Kg)) quarter gQ
  obtain ⟨f,hf,_,buyA⟩ := angular_moment_entry_at (gain:=g) degree hr ha quarter (gg.trans gA)
  obtain ⟨m,hm,_,buyG⟩ := exists_fixed_positive_primary_entry n stage par (max 1 Kg) (tol/4)
    (le_max_left _ _) quarter
  refine ⟨min b (min m f),lt_min hb (lt_min hm hf),(min_le_left _ _).trans b1,?_⟩
  intro h hh small
  let d₁ := Real.sqrt (h^a)
  let d₂ := Real.sqrt (h^(a+2*par.β))
  let step := d₂*h^par.β
  let w := (1+32:ℝ)*h^(a/2-a/640)/128
  let A₀ := (h^a)^(-3:ℝ)*h^(-(a/32))
  let left := ((d₂/d₁)^(Q+1)+(step/d₂)^(fixedPrimaryMeshOrder par p))*Kg+Ka*(radius*h^par.β)^(degree+1)
  let right := Kc*(d₂/d₁)^(Q+1)
  have h1 := small.trans ((min_le_left _ _).trans b1)
  have hhQ := buyQ h hh (small.trans (min_le_left _ _))
  have pure : max Kc Kg*(h^par.β)^(Q+1)≤(tol/4)*h^g := by simpa only [one_mul] using hhQ
  have angle := buyA h hh (small.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have grid := (buyG h hh (small.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (a+2*par.β) (Or.inr rfl)).1
  have mesh := (((exists_fixed_flight_mesh_order par p).choose_spec.2 h hh h1
    (a+2*par.β) (Or.inr rfl)).2.2)
  have exactMesh : (step/d₂)^(fixedPrimaryMeshOrder par p) ≤ (d₂/w)^(p+1) := mesh
  have nonneg : 0≤(step/d₂)^(fixedPrimaryMeshOrder par p) := by dsimp [step,d₂]; positivity
  have gridFee : Kg*(step/d₂)^(fixedPrimaryMeshOrder par p) ≤ (tol/4)*h^g := by
    calc
      _ ≤ max 1 Kg*(d₂/w)^(p+1) := mul_le_mul (le_max_right _ _) exactMesh nonneg (zero_le_one.trans (le_max_left _ _))
      _ ≤ (tol/4)*h^(9/8:ℝ) := grid
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 gg.le) quarter.le
  have dp : 0<d₁ := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have roots : d₂=d₁*h^par.β := by
    dsimp only [d₁,d₂]
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_add hh]
    congr 1 <;> ring
  have ratio : d₂/d₁=h^par.β := by rw [roots]; field_simp [dp.ne']
  have gn : 0≤(h^par.β)^(Q+1) := pow_nonneg (Real.rpow_nonneg hh.le _) _
  have main := (mul_le_mul_of_nonneg_right (le_max_right Kc Kg) gn).trans pure
  have leftFee : left ≤ (3*tol/4)*h^g := by
    dsimp only [left]; rw [ratio]; linarith only [main,gridFee,angle]
  have rightFee : right ≤ (tol/4)*h^g := by
    dsimp only [right]; rw [ratio]
    exact (mul_le_mul_of_nonneg_right (le_max_left Kc Kg) gn).trans pure
  change left≤(3*tol/4)*h^g ∧ right≤(tol/4)*h^g ∧ h^2*A₀*(left+right)≤tol*h^(2+1/8:ℝ)
  refine ⟨leftFee,rightFee,?_⟩
  have restore : h^2*A₀*h^g=h^(2+1/8:ℝ) := by
    dsimp only [A₀]
    rw [←Real.rpow_natCast h 2,←Real.rpow_mul hh.le,←Real.rpow_add hh,←Real.rpow_add hh,←Real.rpow_add hh]
    congr 1 <;> dsimp only [g] <;> ring
  have factor : 0≤h^2*A₀ := mul_nonneg (sq_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (Real.rpow_nonneg hh.le _) _) (Real.rpow_nonneg hh.le _))
  calc
    _≤(h^2*A₀)*(tol*h^g) := mul_le_mul_of_nonneg_left (by linarith only [leftFee,rightFee]) factor
    _=tol*(h^2*A₀*h^g) := by ring
    _=tol*h^(2+1/8:ℝ) := by rw [restore]
```

## One actual first amplitude carrying the higher observations

The following stronger producer fixes the actual calibrated parameters and radial degree before it chooses the correction family. It uses `Q = max (L - 520) degree`, quotes at the higher grade, and buys `sourceAt ≥ quoteJ + 2*(L+1) + 514`. It selects the initial amplitude only once, with the fine entry included in that same purchase. The output retains the predicate at that actual amplitude and every smaller amplitude from the same zero-budget value. The original smoothness witness for `d` is preserved: the degree-positivity witness is named `degPositive` to avoid shadowing it.

This declaration depends on the complete target-floor producer in the historical packet, `elect_full_quartic_polar_history_at_source_entries`, `OriginalTightFeedbackHistoryAtSource`, and the same-family high-observation companions. Those dependencies are not claimed as native PASS or as already merged into their foreign modules. The true normalized `-E₄₀/A₀` start, its early uniform tensor fee, and the actual positive/mesh/angular reconstruction consumers still must be supplied. In particular, the canonical `solvedSourceFees` and `radialStageSourceFees` currently read the original `site.demand`; their names alone do not identify the fourth-mode tensor. No new assumption is being attached to the intended embedding theorem.

```lean
include hh rawSmooth in
theorem OriginalMaterialQuoteSamplingAtWithTargetFloor.initial_quartic_history_at_calibrated_fourth_entry
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAtWithTargetFloor (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.sampledBookPrices quadratic ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ ballRadius>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀ {Test Idx F₁ : Type} [Fintype Test] [Fintype Idx] [DecidableEq Idx]
        [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        (dual : Module.Basis Idx ℝ (StrongDual ℝ Model)) (normal : Module.Basis Idx ℝ F₁)
        (inverse : ℕ → Fin 3 → MixedInverseRates) (kernels : ℕ → Fin 3 → MaterialGridKernelCosts)
        (costs : ℕ → NativeGridSeedCosts) (dimension : ℕ → Test → ℕ)
        (exponent : ℕ → Test → {s:ℝ // 0<s}),
      let old := fun k : ℕ => Checks.outputGrade (blockExponent (k+1))
      let rates := fun (k : ℕ) (i : Fin 3) => MaterialGridKernelCosts.rates normal (inverse k i)
      let parAt := fun k : ℕ => pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual normal atlas geometry
        k (old k) (rates k) (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry
          k (old k) 1 1 (dimension k) (exponent k) 1 1 1 1)
      let sheets := ∑ i : «ι», Fintype.card (A.Label i true)
      let spectral := fun k : ℕ => commonMaterialSpectralFraction
        (fun i => (kernels k i).spectralFraction j₀ dual normal (inverse k i))
      let roomCap := materialClusterRoomPrice (n:=n) M «ι»
      ∃ degree slots : ℕ→ℕ, ∃ reserve velocity : ℕ→ℝ,
      (∀ k₀, 0<degree k₀ ∧ (9/8:ℝ) < ((degree k₀+1:ℕ):ℝ)*(parAt k₀).β ∧
        0<slots k₀ ∧ 0<reserve k₀ ∧ 0<velocity k₀ ∧
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤A.momentArityBound)→RadialMomentStrata arity (degree k₀) (slots k₀) (reserve k₀) ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k₀)≤(velocity k₀)) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts (costs k₀) order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged atlas geometry k₀ (old k₀)
        (physicalMaterialOverlap (n:=n) M «ι»*sheets) (slots k₀) (dimension k₀) (exponent k₀) mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual normal atlas geometry k₀ (old k₀) (rates k₀) raw
      par=(parAt k₀) ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=qFrame)
        j₀ dual normal atlas geometry k₀ (old k₀) (rates k₀) raw fraction ∧ cap≤1 ∧
        ∀h:ℝ,∀hp:0<h,h≤cap→
        OriginalChargedRadialMeshAt atlas geometry par (spectral k₀) (commonMaterialDeterminantPrice raw.determinant) h hp ∧
        ∀j:Test,
        let e:=blockExponent k₀
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*(slots k₀):ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/(reserve k₀)*h^(par.η-par.β)+(twoDraw j:ℝ)/(reserve k₀)^2*
          h^(((exponent k₀) j:ℝ)*par.η-2*((dimension k₀) j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1) ∧
      let L₀ := fun k:ℕ => nativeGridFeedbackDepth n k
      let Q := fun k:ℕ => max (L₀ k-520) (degree k)
      let quoteJ := fun k:ℕ => quarticFeedbackBase (old k+Q k+3) (L₀ k) (0:Fin 2).castSucc+3
      let sourceAt := fun k:ℕ => max (physicalQuarticFeedbackOrder k (L₀ k)) (quoteJ k+2*(L₀ k+1)+514)
      (∀ k, 1/8+3*blockExponent k+blockExponent k/32 < ((Q k+1:ℕ):ℝ)*(parAt k).β ∧
        quarticFeedbackBase (old k) (L₀ k) (0:Fin 2).castSucc+Q k+5 ≤ quoteJ k ∧
        quoteJ k+2*(L₀ k+1)+514 ≤ sourceAt k) ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (sourceAt 0+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ k, (chosen.block (k+1)).grade=old k) ∧
      (∀ k, CorrectionSourceObservation atlas (chosen.block k) (sourceAt k)) ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      let extra:=Q 0+3
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll ∧
      A.LayoutTargetFloor (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ballRadius ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      let par:=parAt 0
      ∀ (bill Kc Kg Ka fineTol:ℝ),0≤bill→0≤Kc→0≤Kg→0≤Ka→0<fineTol→
      ∃ fineEntry>0,fineEntry≤1 ∧
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) (min ceiling fineEntry)
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          originalFourthSpendAt par (Q 0) (degree 0) r Kc Kg Ka fineTol h₀ ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2 ∧ originalFourthSpendAt par (Q 0) (degree 0) r Kc Kg Ka fineTol amplitude) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistoryAtSource (sourceAt:=sourceAt) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨_,_,_,book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,ballRadius,ballPos,quotes⟩:=sample
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,ballRadius,ballPos,geometry,cover,cap₂,capPos,capOne,smoothing,?_⟩
  intro Test Idx F₁ fTest fIdx di ng ns dual normal inverse kernels costs dimension exponent
    old rates parAt sheets spectral roomCap
  have entryAt (k:ℕ) := calibrated_joint_radial_cell_entry (tensor:=j₀) (codim₁:=qFrame)
    dual normal atlas geometry k (old k) sheets A.momentArityBound (inverse k) (kernels k)
    (costs k) (dimension k) (exponent k) (9/8)
  choose degree degPositive gap slots hs reserve hr velocity hv layout charged using entryAt
  refine ⟨degree,slots,reserve,velocity,fun k=>⟨degPositive k,gap k,hs k,hr k,hv k,layout k,charged k⟩,?_⟩
  intro L₀ Q quoteJ sourceAt
  have numeric (k:ℕ) : 1/8+3*blockExponent k+blockExponent k/32 < ((Q k+1:ℕ):ℝ)*(parAt k).β ∧
      quarticFeedbackBase (old k) (L₀ k) (0:Fin 2).castSucc+Q k+5 ≤ quoteJ k ∧
      quoteJ k+2*(L₀ k+1)+514 ≤ sourceAt k := by
    have enough : (9/8:ℝ) < ((degree k+1:ℕ):ℝ)*(parAt k).β := gap k
    have inc : ((degree k+1:ℕ):ℝ) ≤ ((Q k+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add_right (le_max_right (L₀ k-520) (degree k)) 1
    refine ⟨(lt_of_lt_of_le ((show 1/8+3*blockExponent k+blockExponent k/32<(9/8:ℝ)
      from by linarith only [blockExponent_le k]).trans enough)
      (mul_le_mul_of_nonneg_right inc (parAt k).beta_pos.le)),?_,le_max_right _ _⟩
    dsimp only [quoteJ,quarticFeedbackBase]
    omega
  refine ⟨numeric,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_source_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder sourceAt (fun k=>le_max_left _ _) unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,observed,high,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,observed,(fun k=>(observed.prices (k+1)).1),high,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro extra
  obtain ⟨quote,same,targetFloor⟩:=quotes ((chosen.block 1).grade+extra)
  refine ⟨quote,same,targetFloor,?_⟩
  intro J sheetFees par bill Kc Kg Ka fineTol billNN hc hg ha ht
  obtain ⟨fineEntry,finePos,fineOne,fine⟩ := original_fourth_spend_entry par (Q 0) (degree 0)
    r Kc Kg Ka fineTol (hδ.le.trans small) hc hg ha ht (numeric 0).1 (gap 0)
  refine ⟨fineEntry,finePos,fineOne,?_⟩
  intro ceiling ceilingPos pdeEntry
  obtain ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt⟩:=quote.initial_entries (rooms:=rooms)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry entryPos (lt_min density.1 (lt_min ceilingPos finePos))
  refine ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,history⟩:=respond request req
  have atFine (x:ℝ) (hx:0<x) (purchased:x≤pdeEntry) :=
    fine x hx (purchased.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨firstPos,requested,geometryPaid,sourcePaid,atFine h₀ firstPos sourcePaid,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,state⟩:=budgets budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact ⟨paid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2,atFine amplitude ampPos paid.2⟩
```

### Remaining exact obligations

- Connect the same high source receipt to the actual first and successor states, preserving the original material and signed test families.
- Use the existing generic room purchaser at the larger auxiliary quote grade; do not increase the actual feedback depth, re-elect β, or silently alter the old spatial mesh.
- Prove the normalized fourth-mode low norm enters the already fixed target ball and prove its high derivatives at fine start `d₁`, with the actual reserved loss and early uniform constants.
- Read the three reconstruction fees from the same physical object, including radial value/joint prices and exactly one factor of the radial radius in the angular term.
- Spend the shared-tail half bound and all geometric, metric and fine thresholds in the same first-amplitude purchase.
- Re-run the actual own two-target native gate after the failed ancestor source is repaired, then resolve any newly exposed own errors and execute both independent axiom queries.

---

# New batch B05: actual bundle transport, election and smoothing

## Active mainline integration: native gate and original-object suppliers

This section supersedes the status and scope claims in the historical packets below. It records source review and complete proof candidates, not a successful native build. All candidate Lean blocks in this section are **UNCOMPILED** and must be inserted by the owner into the existing canonical module and its original namespace/section. They introduce no new build files. The unconditional `CriticalEmbedding.PrescribedMetricTarget`, the exact paper Theorem 1, whole-repository `lake build`, and the final theorem's independent axiom query remain **OPEN**.

### Native gate: distinguish execution from acceptance

| Fixed source / request | Actual evidence | Remaining acceptance |
|---|---|---|
| `78f7281331b15693cb6aee441d0506b1eece3c41`, [request 7527016168](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7527016168) | [FAIL 7527067446](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7527067446); full [build.log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/3f837317a965dca9c8343914e68f926b4a791746/runs/20261208-183401-c7527016168/build.log) read; lake 46.31 s, exit 1; total 83.99 s | `NativeMaterialHom` only Ran; `NativeMaterialPolynomial` not Built; both requested axiom queries did not run. |
| `2dd6989163e1a5398fb4acf986390962c1197a46`, shared [request 7527230383](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7527230383) | [FAIL 7527426233](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7527426233); full [build.log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ca35ad54b2f220287085df676053e97208759aea/runs/20261208-184423-c7527230383/build.log) read; lake 27.36 s, exit 1; total 192.50 s | Normal/Ambient only Replayed in this receipt; no independent query acceptance. The rank helper timed out and `PhysicalIntegerUnitPrices` failed. |
| `dc94ee98a6cac677a65dea3c91e9b8c9cf10b7a1`, shared [request 7527790841](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7527790841) | [FAIL 7528103302](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7528103302); full [build.log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/3a754234fc2786cb52ba47daa65bf7c2f40a1b12/runs/20261208-190020-c7527790841/build.log) read; lake 600.41 s, exit 1 | `CoupledMasterRank` actually Built in 39 s; `PhysicalIntegerUnitPrices` actually Built in 58 s. This establishes source compilation within a failed shared gate, not independent axiom-query acceptance. |
| `ee89e704762b0f7ff1c794e2f79bd7e427da4ec8`, [request 7528075378](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7528075378) | [FAIL 7528550906](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7528550906); full [build.log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e79efe30468d838d0b08b9caefc54c85261f9be9/runs/20261208-191011-c7528075378/build.log) read; lake 814.47 s, exit 1; total 948.77 s | Only failing module: old `NativeGammaKernel` with nine timeout diagnostics. 47 B05 ancestors actually Built, but `NativeMaterialHom` only Ran, `NativeMaterialPolynomial` not Built, and both independent queries did not run. |
| `5bc48e935af23944c992ddcac2e5e604b31c5fab`, shared [request 7528351046](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7528351046) | [FAIL 7528504227](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7528504227); full [build.log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a6569a3670caf7a3fb57eb51328c230e2a20596a/runs/20261208-191949-c7528351046/build.log) read; lake 227.54 s, exit 1; total 282.64 s | `NativeGammaKernel` actually Built in 45 s. The next known B05 chart ancestor fails in `NativeHeldKernelCharts`; the rewritten-seed and original-pencil failures belong to other shared branches. This gate is not accepted. |

The B05 source blobs remain `14e94c4de595fb56d7e3ad4e931cfe2a8505637c` (`NativeMaterialHom.lean`) and `dea9aa45f4489d20c38e9eaa105dce803802cdae` (`NativeMaterialPolynomial.lean`), literally unchanged from the previous request. The new request is justified by an actual repaired ancestor, not by rerunning an unchanged failed tree. The [current rank helper](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ee89e704762b0f7ff1c794e2f79bd7e427da4ec8/CriticalEmbedding/Coefficients/CoupledMasterRank.lean) now uses Mathlib's `LinearMap.linearIndependent_iff_of_injOn` and a separate matrix-rank lemma. The older `preserves`/two finite-sum expansion candidate and all old line-specific repairs are retired.

### Current native repairs adopted upstream; validation pending

The [mainline commit `74e04c79d0c8123c797bd473cc65e78ede820e4f`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/74e04c79d0c8123c797bd473cc65e78ede820e4f) modifies the current chart, rewritten-seed and original-pencil sources. The root fetched their full new content. The earlier line-specific candidates are retired; a changed source is not yet a native PASS.

| Existing canonical module | New Git blob | Source change actually observed |
|---|---|---|
| `NativeHeldKernelCharts.lean` | `8cdb82cf91b37618f2c935c1c7605c4dd4b32325` | Explicit original model `I` at the chart readers; complete scalar/coordinate-family arguments to `contDiff_apply`; original basis and chart center retained. |
| `NativeRewrittenSeed.lean` | `a6a67cbe78db34a398912e91e0b42a207e839b7b` | Both proof-local finite-index helpers use `Type`; public `E`, `H`, `M` remain generic. |
| `OriginalHeldPencil.lean` | `c3b9a10010d43750db6bd65781392346c3546e57` | Explicit bilinear subtype readings and specified kernel maps, plus the actual diagonal identity. This owner implementation differs from the retired B05 proof variant. |

The two B05 targets reach `NativeHeldKernelCharts` through `NativeFrozenNormalEpi → NativeHeldKernelTransport → NativeHeldHomotopy → NativeHeldLineCancellation → NativeStableHeld`. Their additional imports do not make the rewritten-seed or original-pencil branches prerequisites. A new fixed-ref B05 [request 7529051763](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7529051763) names the same two targets and the same two public axiom queries at `74e04c79`; its four-line body was read back exactly. Its receipt is **pending at this checkpoint**. The B05 source files remain byte-for-byte unchanged. Further unseen downstream errors may still appear.

### Current mathematical dependency boundary

Read against [mainline S](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ef157e0bd236b93ac9d9a989dd0a5aab0dbf381/CriticalEmbedding/Coefficients/NativeMeasuredSmoothedShape.lean) (blob `372f1ac7f33f023e0801431bfae0994b530e85f7`) and [mainline E](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ef157e0bd236b93ac9d9a989dd0a5aab0dbf381/CriticalEmbedding/Coefficients/NativeSmoothedShapeElection.lean) (blob `f670a89b2fb52344af9cd4ba901c791dc5150d9b`). Newer source must be rebased at the same named declarations before inserting a candidate.

| Edge | Reused source / completed candidate | Concrete remaining consumer |
|---|---|---|
| Same radial history → purchased row jets | E now carries `PurchasedNormalRowBounds` with the actual `R`, `E₀`, stage and window. `charged_physical_grid_geometry` supplies the actual observer row and carrier-map prices. | Carry the same registered full `(row, drow)` half-radius certificate; an old raw `< δ₁` bound alone does not establish the half-radius bound. |
| Registered frame → fixed global solver bases | The finite determinant fee below pays both the row-basis and covector-basis changes, with its constant before the later row/isometry. | Apply to the same registered bases; use the actual chart stress transport and original grid-center matrix. The aligned-basis special case is insufficient for arbitrary fixed global bases. |
| Original physical cutoff → smaller slow scale | `selected_mask_prices_on_slow_scale` keeps the original `PhysicalBumps` and explicitly proves scale monotonicity. | Thread `maskWidth` separately from the slow width through the existing same-start mean/position consumer. Do not replace the physical cutoff by a new one. |
| First scalar purchase → positive small target radius | The three `MaterialTargetJets` candidates below expose a positive radius for the same scalar, before all later grades and states. | Thread the companion certificate through the original quote and same room/template witness. No new `WeakMaterialQuote` field or second choice of room is needed. |
| Full Gram remainder → early weighted price | The explicit-fee arithmetic below preserves the original law, its mass bound and derivative-dependent weight. | Supply the actual non-ground `gramHistory` and receiver jets on the purchased center/receiver sets. A `repeatGroundCoefficient` price does not pay this history. |
| Fourth-order mean → installed estimate | `fourth_mean_entry` proves the numeric leaf with all three strict exponent gaps displayed. | The fixed canonical Taylor order is quantitatively incompatible with the fine-width exponent requirement under the actual elected parameters; see the precise open gate below. It must not be hidden as a new hypothesis of the final consumer. |

Every branch must keep the same original map, primary real/imaginary fields, full squared Gram, first scalar, source law, start value, selected atoms and installed room. A compact maximum chosen after the final amplitude is not an early price. A law already carrying the original density must not be charged that density a second time.

### Registered determinant comparison: both fixed global bases

Proposed insertion in E's existing registered-pencil section, using its existing `nativeRegisteredPencilMatrix_change`. The fee is independent of the later kernel row and isometry. Empty finite index types are allowed. No basis normalization or equality with the registered basis is assumed.

```lean
private theorem finite_matrix_entry_det_cap {I : Type*} [Fintype I] [DecidableEq I] (R : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ A : Matrix I I ℝ, (∀ i j, |A i j| ≤ R) → |A.det| ≤ H := by
  classical
  let val : (I → I → ℝ) → ℝ := fun a => |(Matrix.of a).det|
  have reg : Continuous val := by
    dsimp only [val]
    apply Continuous.abs
    simp only [Matrix.det_apply',Matrix.of_apply]
    fun_prop
  obtain ⟨B,bound⟩ := (isCompact_closedBall (0 : I → I → ℝ) (max 0 R)).bddAbove_image reg.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro A hA
  have mem : (fun i j => A i j) ∈ Metric.closedBall (0 : I → I → ℝ) (max 0 R) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_left 0 R)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (le_max_left 0 R)).mpr fun j =>
        (by simpa only [Real.norm_eq_abs] using (hA i j).trans (le_max_right 0 R))
  exact (bound ⟨fun i j => A i j,mem,rfl⟩).trans (le_max_right _ _)

private theorem registered_kernel_basis_det_fee {I V S F : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare V) (dual : Module.Basis I ℝ (StrongDual ℝ V))
    (basis : Module.Basis I ℝ F) (R C : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z], ∀ (row : S →L[ℝ] Z) (e : row.ker ≃ₗᵢ[ℝ] F)
      (r : I → row.ker) (b : I → StrongDual ℝ V),
      (∀ i, ‖r i‖ ≤ R) → (∀ j, ‖b j‖ ≤ C) → ∀ ξ : StrongDual ℝ V,
      |(nativeRegisteredPencilMatrix tensor b (fun i => (r i:S)) ξ).det| ≤
        H*|(nativeRegisteredPencilMatrix tensor dual (fun i => (e.symm (basis i):S)) ξ).det| := by
  classical
  letI : FiniteDimensional ℝ F := Module.Finite.of_basis basis
  let Ar := ∑ i : I, ‖(basis.coord i).toContinuousLinearMap‖
  let Br := ∑ i : I, ‖(dual.coord i).toContinuousLinearMap‖
  obtain ⟨ha,ha₁,pa⟩ := finite_matrix_entry_det_cap (I:=I) (Ar*R)
  obtain ⟨hb,hb₁,pb⟩ := finite_matrix_entry_det_cap (I:=I) (Br*C)
  have hprod : (1:ℝ) ≤ ha*hb := by simpa only [one_mul] using
    (mul_le_mul ha₁ hb₁ zero_le_one (zero_le_one.trans ha₁))
  refine ⟨ha*hb,hprod,?_⟩
  intro Z _ _ row e r b rr cb ξ
  let A : Matrix I I ℝ := fun i k => basis.repr (e (r i)) k
  let B : Matrix I I ℝ := fun k l => dual.repr (b l) k
  let back : F →L[ℝ] S := row.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have er (i:I) : (r i:S) = ∑ k,A i k • (e.symm (basis k):S) := by
    calc
      _ = back (e (r i)) := by simp [back]
      _ = back (∑ k,basis.repr (e (r i)) k • basis k) := congrArg back (basis.sum_repr _).symm
      _ = _ := by simp only [map_sum,map_smul] <;> rfl
  have ec (l:I) : b l = ∑ k,B k l • dual k := (dual.sum_repr _).symm
  have entriesA (i k:I) : |A i k| ≤ Ar*R := by
    calc
      _ = ‖(basis.coord k).toContinuousLinearMap (e (r i))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(basis.coord k).toContinuousLinearMap‖*‖e (r i)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Ar*R := mul_le_mul
        (Finset.single_le_sum (fun j _ => norm_nonneg ((basis.coord j).toContinuousLinearMap)) (Finset.mem_univ k))
        (by simpa only [e.norm_map] using rr i) (norm_nonneg _)
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
  have entriesB (k l:I) : |B k l| ≤ Br*C := by
    calc
      _ = ‖(dual.coord k).toContinuousLinearMap (b l)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(dual.coord k).toContinuousLinearMap‖*‖b l‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Br*C := mul_le_mul
        (Finset.single_le_sum (fun j _ => norm_nonneg ((dual.coord j).toContinuousLinearMap)) (Finset.mem_univ k))
        (cb l) (norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [nativeRegisteredPencilMatrix_change tensor dual b (fun i => (e.symm (basis i):S))
    (fun i => (r i:S)) A B er ec ξ, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pa A entriesA) (pb B entriesB) (abs_nonneg _) (zero_le_one.trans ha₁)) (abs_nonneg _)
```

### Preserve the actual registered half-window

Proposed insertion next to `HaarMenu.CommonPair` in S, in the same section with `δpos`, `δsmall`, `book`, `r` and the original menu parameters. Each registered member is selected before `∀ z ∈ P.window`. The later source construction already supplies distance at most `δ₁/2`; the initial one uses this radius exactly.

```lean
def OriginalTerminalTemplates.Anchors.HaarMenu.RegisteredHalfWindow
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) : Prop :=
  ∀ j:Fin P.count,
    let l:anchors.Label i true := (menu.index j).val
    ∃ p:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ member:p∈(anchors.family i true l.1).window l.2,
        ∀ z∈P.window,
          let live := anchors.matched l p member
          let fixed := anchors.frozen l
          _root_.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book) ≤ r/2 ∧
          _root_.dist (frozen_mean_jet N (fixed.mark,fixed.action) z)
            ((live.mark,live.action),live.nominalJetPair book) < r

theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_half_of_common
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (common:menu.CommonPair anchors hx stamp kernel frames nominal)
    (close:∀ z∈P.window,_root_.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2) :
    menu.RegisteredHalfWindow anchors hx stamp kernel frames := by
  intro j l
  obtain ⟨p,member,eqn⟩ := common j
  refine ⟨p,member,?_⟩
  intro z hz live fixed
  have jet : _root_.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁/2 := by
    rw [show live.nominalJetPair book=nominal from eqn]
    exact close z hz
  have stem : _root_.dist (fixed.mark,fixed.action) (live.mark,live.action)<δ₁ :=
    ((anchors.family i true l.1).stem_near l.2 p member).trans_le
      (by linarith only [δpos])
  exact ⟨jet.trans (half_le_half δsmall),
    (max_lt_iff.mpr ⟨stem,jet.trans_lt (half_lt_self δpos)⟩).trans_le δsmall⟩
```

At the two original receipt exits, use `MaterialEstimateWithRows keepRows (Nonempty (menu.WindowReceipt ...)) (menu.RegisteredHalfWindow ...)`. Construct `half` from the same `registered` and `prices` on the same domain, then return `MaterialEstimateWithRows.of_pair keepRows receipt half`. In the radial trace, generalize only this receipt slot to a `WithHalf keepRows` companion. Pass the same `issued` through the existing tuple; project the old receipt when needed. Do not independently choose a second `P`, `R`, label list or registration.

### Separate the physical mask width from the slow scale

Proposed replacement companion in E's existing `ReachedGaussianPartition` section. The physical amplitude is first priced at `maskWidth`; the only reduction is the explicit inequality `w ≤ maskWidth`. The multiplier still uses the requested slow width `w`.

```lean
theorem ReachedGaussianPartition.selected_mask_prices_on_slow_scale (i:↥E₀.labels)
    (maskWidth w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R maskWidth)
    (fit:(w:ℝ)≤maskWidth) (within:(v:ℝ)≤w)
    (siteSmall:(site.scale:ℝ)≤1) (u₀ u₁:Model) (J:ℕ) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let α:=materialChartPart e (E₀.amplitude R i)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let L:=max 1 (max ‖u₀‖ ‖u₁‖)
    ∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s)
      (L^2*(2^J*A*A)) := by
  intro e O α A L s
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have orig:O⊆CenteredGaussianMenu.sourceInterior site (owner i.val):=
    subset_closure.trans (R i.val).source
  obtain ⟨_,pr⟩:=E₀.physical_amplitude_observer R (maskWidth:ℝ) bumps siteSmall (J+1) (owner i.val) O orig
  have on:EqOn α ((E₀.amplitude R i) ∘ (e.symm:Model→M)) e.target:=
    fun _ hz=>materialChartPart_on_target e (E₀.amplitude R i) hz
  have purchased:WeightedJetBound (J+1) maskWidth O α A:=by
    refine ⟨(pr i).1,?_⟩
    intro k hk z hz
    have h:e.target∈𝓝 z:=e.open_target.mem_nhds ((E₀.equation R i).inside hz)
    have «near»:α=ᶠ[𝓝 z] ((E₀.amplitude R i) ∘ (e.symm:Model→M)):=eventuallyEq_of_mem h on
    rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds]
    exact (pr i).2 k hk z hz
  have native:WeightedJetBound (J+1) w O α A :=
    ⟨purchased.1,fun k hk z hz =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le fit k) (norm_nonneg _)).trans
        (purchased.2 k hk z hz)⟩
  have smooth:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  have L1:1≤L:=le_max_left _ _
  have Lpos:0<L:=zero_lt_one.trans_le L1
  let b₀:=L⁻¹ • u₀
  let b₁:=L⁻¹ • u₁
  have unit (u:Model) (hu:‖u‖≤L):‖L⁻¹ • u‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Lpos,←div_eq_inv_mul]
    exact (div_le_one Lpos).2 hu
  have b₀one:‖b₀‖≤1:=unit _ ((le_max_left _ _).trans (le_max_right _ _))
  have b₁one:‖b₁‖≤1:=unit _ ((le_max_right _ _).trans (le_max_right _ _))
  have input:=scaledMaterialMaskWeight_price α openO smooth.contDiffOn Subset.rfl w J native b₀ b₁ b₀one b₁one s
  let normField:=fun z=>scaledMaterialMaskWeights α (w:ℝ) b₀ b₁ z s
  have price:=weighted_jet_scale_comparison normField O w v J input (le_refl (1:ℝ))
    (by simpa only [one_mul] using within)
  have hprice:WeightedJetBound J v O normField (2^J*A*A):=by simpa only [one_pow,one_mul] using price
  have regular:ContDiffOn ℝ ∞ normField O:=
    scaledMaterialMaskWeights_smooth α openO smooth.contDiffOn w b₀ b₁ s
  have eqn:scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s=(fun z=>L^(maskedCutDerivativeCount s) • normField z):=by
    funext z
    fin_cases s <;> simp [normField,scaledMaskedMultiplier,maskedMomentMultiplier,maskedCutDerivativeCount,
      scaledMaterialMaskWeights,b₀,b₁,map_smul,smul_eq_mul] <;> field_simp [Lpos.ne'] <;> ring
  have amplified:=weighted_jet_fixed_scalar normField openO regular Subset.rfl v J hprice (L^(maskedCutDerivativeCount s))
  have less:|L^(maskedCutDerivativeCount s)|*(2^J*A*A)≤L^2*(2^J*A*A):=by
    rw [abs_of_nonneg (pow_nonneg Lpos.le _)]
    apply mul_le_mul_of_nonneg_right _ hprice.1
    apply pow_le_pow_right₀ L1
    fin_cases s <;> decide
  rw [eqn]
  exact ⟨amplified.1.trans less,fun k hk z hz=>(amplified.2 k hk z hz).trans less⟩
```

In the original padded-position bridge, preserve the actual argument order of the new two-width head: the positive-width bound `one` and then the scale-fit proof. An uncompiled wrapper that passes `le_rfl` in the old `one` position is not an accepted interface.

### Same first scalar, with a positive target ball

Proposed insertions in [MaterialTargetJets.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5de5467f658c363ca5e8335a527ec55cf7c13c8a/CriticalEmbedding/Endpoint/MaterialTargetJets.lean), source blob `08a9397477dda69379c085ce348055efaf26f198`: the definition before the geometry-control producer, the strengthened private producer after the original producer, and the strengthened public producer after the original template-floor theorem. They retain `scalar = R * (1 + cap)` with `R = 1 + ∑ reserve`; the new radius is `R⁻¹`. The proof uses the already purchased reserve, rather than a later compactness choice.

```lean
def NativeTemplateTargetFloor (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Type*} [Fintype I] (count dim : I → ℕ) (label : (a:I) → Fin (count a))
    (M₀ γ scalar radius : ℝ) : Prop :=
  ∀ p : (a : I) → (Fin (count a) → V) × ((V →L[ℝ] E (dim a)) × (ℝ × ℝ)),
    ‖p‖ ≤ M₀ →
    (∀ a (u : E (dim a)), ‖u‖=1 →
      ∃ j : Fin (count a), γ ≤ inner ℝ ((p a).2.1 ((p a).1 j)) u) →
    ∀ (a:I) (H:V), ‖H‖≤radius →
      let v := fun j : Fin (count a) => (p a).2.1 ((p a).1 j)
      1 ≤ scalar * Real.exp (inner ℝ (v (label a)) (matrixExponentialMomentInverse v 0)) +
        (p a).2.2.1 ^ 2 * inner ℝ (v (label a))
          ((matrixExponentialHessian v 0).inverse ((p a).2.1 H))
```


```lean
private theorem exists_native_geometry_control_with_small_targets
    {n : ℕ} {ι M : Type*} {I : Type uMTJLabel} {S : Type} [Fintype ι] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (count dim : I → ℕ) (label : (a : I) → Fin (count a))
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧
      (∀ B C : ℝ, 0 ≤ B → reserve*(1+B) ≤ C →
        NativeTemplateTargetFloor (StrongDual ℝ S) count dim label M₀ γ C B) ∧
      ∀ (N : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
          ∀ (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M) (i : ι) (σ : ℝ)
            (F : M → E (criticalDim n)) (D : NormalMeanChart S k F (site.chart i) σ)
            (A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Kθ)
            (G : SpatialGaussianFamily A J)
            (bslow v : {r : ℝ // 0 < r}), (v : ℝ) ≤ bslow →
          ∀ raw : E n → (a : I) →
              (Fin (count a) → StrongDual ℝ S) ×
                ((StrongDual ℝ S →L[ℝ] E (dim a)) × (ℝ × ℝ)),
            ContDiffOn ℝ ∞ raw D.domain →
            (∀ x ∈ D.domain, ‖raw x‖ ≤ M₀) →
            (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ D.domain,
              (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice) →
            (∀ x ∈ D.domain, ∀ a : I, ∀ u : E (dim a), ‖u‖ = 1 →
              ∃ j : Fin (count a),
                γ ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
          ∀ (coordinates : (z : D.domain) → (a : I) →
              (D.row z.1).ker ≃L[ℝ] E (dim a))
            (enumeration : (z : D.domain) → (a : I) →
              Fin (count a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
            (∀ (z : D.domain) (a : I),
              enumeration z a (label a) = (G.labels z (names a)).2) →
            (∀ (z : D.domain) (a : I) (j : Fin (count a)),
              (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
            (∀ (z : D.domain) (a : I) (H : StrongDual ℝ S),
              (raw z.1 a).2.1 H = coordinates z a (D.projectMean z.1 z.2 H)) →
            (∀ (z : D.domain) (a : I),
              (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
            (∀ (z : D.domain) (a : I),
              (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
            ForcingJet N v D.domain D.domain (D.zeroMeanOffset A) C₀ ∧
            ForcingJet N v D.domain D.domain (D.zeroMeanResponse A) Cᵤ ∧
            ∀ (bound C : ℝ), 0 ≤ bound → reserve * (1 + bound) ≤ C →
              ∀ (z : D.domain) (a : I), (A z).guard (G.labels z (names a)).1 = 1 →
                ∀ H : StrongDual ℝ S, ‖H‖ ≤ bound →
                  1 ≤ (A z).selected 0 C H (G.labels z (names a)).1 (G.labels z (names a)).2 := by
  classical
  let K := MTJUniform.marginSet (V := StrongDual ℝ S) count dim M₀ γ
  let W := MTJUniform.signedSet (V := StrongDual ℝ S) count dim
  have openW : IsOpen W := MTJUniform.signedSet_open (V := StrongDual ℝ S) count dim label
  have compactK : IsCompact K := MTJUniform.marginSet_compact (V := StrongDual ℝ S) count dim M₀ γ
  have inside : K ⊆ W := MTJUniform.marginSet_subset (V := StrongDual ℝ S) count dim M₀ γ hγ
  obtain ⟨reserve, reservePos, reservePaid⟩ :=
    exists_native_configuration_reserve (V := StrongDual ℝ S) count dim label M₀ γ hγ
  refine ⟨reserve, reservePos, ?_, ?_⟩
  · intro B C hb hc p hp hull a H hH v
    exact reservePaid p ⟨hp,hull⟩ a B C hb hc H hH
  intro N slowPrice slowOne
  obtain ⟨C₀, hC₀, pay₀⟩ := exists_native_material_pullback_price n N openW compactK inside
    (MTJUniform.fullOffset label) (MTJUniform.fullOffset_smooth (V := StrongDual ℝ S) count dim label)
    slowPrice slowOne
  obtain ⟨Cᵤ, hCᵤ, payᵤ⟩ := exists_native_material_pullback_price n N openW compactK inside
    (MTJUniform.fullResponse label) (MTJUniform.fullResponse_smooth (V := StrongDual ℝ S) count dim label)
    slowPrice slowOne
  refine ⟨C₀, Cᵤ, hC₀, hCᵤ, ?_⟩
  intro k J _ names P _ _ _ _ _ Kθ site i σ F D A G bslow v fit raw smooth bound slow
    margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  have inK : MapsTo raw D.domain K := fun x hx ↦ ⟨bound x hx, margin x hx⟩
  have readSelected (z : D.domain) (a : I) (q : ℕ) (C : ℝ) (H : StrongDual ℝ S) :
      (A z).selected q C H (G.labels z (names a)).1 (G.labels z (names a)).2 =
        (if q = 0 then C * (raw z.1 a).2.2.2 ^ 2 else 0) *
          MTJUniform.weight label a (raw z.1) + MTJUniform.response label a (raw z.1) H := by
    let Q := (A z).menu (G.labels z (names a)).1
    let p := fun j : Fin (count a) ↦ coordinates z a
      (D.projectMean z.1 z.2 (Q.column (enumeration z a j)))
    let base : ℝ := if q = 0 then C * (raw z.1 a).2.2.2 ^ 2 else 0
    let mask : ℝ := (raw z.1 a).2.2.1
    have rows : p = MTJUniform.vec (raw z.1) a := by
      funext j
      exact ((sameRead z a ((raw z.1 a).1 j)).trans
        (congrArg (fun W : StrongDual ℝ S ↦ coordinates z a (D.projectMean z.1 z.2 W))
          (sameColumn z a j))).symm
    have ht := Q.intensity_eq_in_coordinates ((A z).signed (G.labels z (names a)).1)
      (enumeration z a) (coordinates z a) base mask H (label a)
    change Q.intensity base mask H (enumeration z a (label a)) =
      base * Real.exp (inner ℝ (p (label a)) (matrixExponentialMomentInverse p 0)) +
      mask^2 * inner ℝ (p (label a)) ((matrixExponentialHessian p 0).inverse
        (coordinates z a (D.projectMean z.1 z.2 H))) at ht
    rw [rows, ← sameRead z a H, named z a] at ht
    change Q.intensity (if q = 0 then C * ((A z).guard (G.labels z (names a)).1)^2 else 0)
      ((A z).mask (G.labels z (names a)).1) H (G.labels z (names a)).2 = _
    rw [← sameGuard z a, ← sameMask z a]
    exact ht
  have namedLeading (z : D.domain)
      (t : (b : Fin (A z).count) → Fin ((A z).menu b).count → ℝ) :
      (A z).leading t = ∑ a : I, t (G.labels z (names a)).1 (G.labels z (names a)).2 • (raw z.1 a).1 (label a) := by
    let term (u : (b : Fin (A z).count) × Fin ((A z).menu b).count) : StrongDual ℝ S :=
      t u.1 u.2 • ((A z).menu u.1).column u.2
    calc
      (A z).leading t = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a : I, term (G.labels z (names a)) := ((names.trans (G.labels z)).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [term]
        rw [sameColumn z a (label a), named z a]
  have offSame : EqOn (D.zeroMeanOffset A) (MTJUniform.fullOffset label ∘ raw) D.domain := by
    intro x hx
    let z : D.domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanOffset, dif_pos hx]
    change (A z).leading ((A z).selected 0 1 (0 : StrongDual ℝ S)) =
      ∑ a : I, ((raw z.1 a).2.2.2^2 * MTJUniform.weight label a (raw z.1)) • (raw z.1 a).1 (label a)
    rw [namedLeading]
    apply Finset.sum_congr rfl
    intro a _
    rw [readSelected]
    simp only [if_pos rfl, one_mul, map_zero, add_zero]
  have respSame : EqOn (D.zeroMeanResponse A) (MTJUniform.fullResponse label ∘ raw) D.domain := by
    intro x hx
    let z : D.domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanResponse, dif_pos hx]
    apply ContinuousLinearMap.ext
    intro H
    change (A z).leading ((A z).selected 1 0 H) - H =
      (ContinuousLinearMap.apply ℝ (StrongDual ℝ S) H)
        (∑ a : I, (MTJUniform.response label a (raw z.1)).smulRight ((raw z.1 a).1 (label a))) - H
    rw [map_sum, namedLeading]
    apply congrArg (fun y : StrongDual ℝ S ↦ y - H)
    apply Finset.sum_congr rfl
    intro a _
    change (A z).selected 1 0 H (G.labels z (names a)).1 (G.labels z (names a)).2 • (raw z.1 a).1 (label a) =
      MTJUniform.response label a (raw z.1) H • (raw z.1 a).1 (label a)
    rw [readSelected]
    simp only [if_neg (by decide : (1 : ℕ) ≠ 0), zero_mul, zero_add]
  have positive (bound C : ℝ) (hb : 0 ≤ bound) (hC : reserve * (1 + bound) ≤ C)
      (z : D.domain) (a : I) (plateau : (A z).guard (G.labels z (names a)).1 = 1)
      (H : StrongDual ℝ S) (hH : ‖H‖ ≤ bound) :
      1 ≤ (A z).selected 0 C H (G.labels z (names a)).1 (G.labels z (names a)).2 := by
    have one : (raw z.1 a).2.2.2 = 1 := (sameGuard z a).trans plateau
    rw [readSelected]
    simpa only [if_pos rfl, one, one_pow, mul_one] using
      (reservePaid (raw z.1) (inK z.2) a bound C hb hC H hH)
  exact ⟨ForcingJet.congr D.openDomain Set.Subset.rfl
      (pay₀ D.domain D.openDomain bslow v fit raw smooth inK slow) offSame,
    ForcingJet.congr D.openDomain Set.Subset.rfl
      (payᵤ D.domain D.openDomain bslow v fit raw smooth inK slow) respSame,
    positive⟩
```


```lean
open scoped NNReal in
theorem SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_with_small_targets
    {n : ℕ} {ι M T : Type*} {S : Type} [Fintype ι] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas ι n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧ ∃ radius > 0,
      (∀ t, NativeTemplateTargetFloor (StrongDual ℝ S) (count t) (dim t) (label t) (M₀ t) (γ t) scalar radius) ∧
      ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 3
        ∃ unit : ℝ≥0,
          ∀ (t : T) (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (win : MixedPriceGeometry atlas) (c : ι → E n) (s : {t : ℝ // 0 < t})
            (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
            (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
          ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
            (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
            (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (fine : ℝ) (hfine : 0 ≤ fine)
            (smallFine : 2*fine ≤ blockExponent r/4096)
            (p : PhysicalIterationState (n:=n) (M:=M))
            (phase : ι → (ℕ ⊕ ℕ) → E n → ℝ) (wavelength : ι → (ℕ ⊕ ℕ) → ℝ),
            PhysicalIterationStandard atlas c s hs B g Fstar ((s:ℝ)*μ) r p →
            2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
            let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
              smallFine p phase wavelength
            let v : {t : ℝ // 0 < t} :=
              ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
            ∀ (i : ι) (D : NormalMeanChart S k site.G (site.chart i) site.slope),
              D.stress = stress →
            ∀ (A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Kθ)
              (G : SpatialGaussianFamily A J)
              (pol : ∀ j : J, GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
              (bslow : {t : ℝ // 0 < t}), (v : ℝ) ≤ bslow →
            ∀ raw : E n → (a : I t) →
                (Fin (count t a) → StrongDual ℝ S) ×
                  ((StrongDual ℝ S →L[ℝ] E (dim t a)) × (ℝ × ℝ)),
              ContDiffOn ℝ ∞ raw D.domain →
              (∀ x ∈ D.domain, ‖raw x‖ ≤ M₀ t) →
              (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ D.domain,
                (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice t) →
              (∀ x ∈ D.domain, ∀ a : I t, ∀ u : E (dim t a), ‖u‖ = 1 →
                ∃ j : Fin (count t a),
                  γ t ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
            ∀ (coordinates : (z : D.domain) → (a : I t) →
                (D.row z.1).ker ≃L[ℝ] E (dim t a))
              (enumeration : (z : D.domain) → (a : I t) →
                Fin (count t a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
              (∀ (z : D.domain) (a : I t), enumeration z a (label t a) = (G.labels z (names a)).2) →
              (∀ (z : D.domain) (a : I t) (j : Fin (count t a)),
                (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
              (∀ (z : D.domain) (a : I t) (H : StrongDual ℝ S),
                (raw z.1 a).2.1 H = coordinates z a (D.projectMean z.1 z.2 H)) →
              (∀ (z : D.domain) (a : I t), (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
              (∀ (z : D.domain) (a : I t), (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
              ForcingJet N v D.domain (D.domain ∩ site.obs i)
                (D.materialMeanDifference A (G.table pol) site.demand scalar 0) (unit : ℝ) ∧
              (∀ (z : D.domain), z.1 ∈ site.obs i → ∀ a : I t,
                (A z).guard (G.labels z (names a)).1 = 1 →
                1 ≤ (A z).selected 0 scalar (D.readGlobalMeanTensor site.demand z.1)
                  (G.labels z (names a)).1 (G.labels z (names a)).2) ∧
              (unit : ℝ) ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) := by
  classical
  have buy (t : T) :
      ∃ reserve : ℝ, 0 < reserve ∧
        (∀ B C : ℝ, 0 ≤ B → reserve*(1+B) ≤ C →
          NativeTemplateTargetFloor (StrongDual ℝ S) (count t) (dim t) (label t) (M₀ t) (γ t) C B) ∧
        ∀ (order : ℕ) (price : ℝ), 1 ≤ price →
          ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
            ∀ (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
              (P : Type uMTJAngle), _ :=
    exists_native_geometry_control_with_small_targets
      (n := n) (ι := ι) (M := M) (S := S)
      (count t) (dim t) (label t) (M₀ t) (γ t) (hM₀ t) (hγ t)
  choose reserve hReserve rawFloor geometryPrices using buy
  obtain ⟨Cₜ, hCₜ, lowPrice⟩ :=
    exists_physicalMixedSite_demand_norm_bound (κ := ℕ ⊕ ℕ) atlas
  let cap := ‖integerFeedbackStressRead stress‖ * Cₜ
  have capNonneg : 0 ≤ cap := mul_nonneg (norm_nonneg _) hCₜ
  let R : ℝ := 1 + ∑ t : T, reserve t
  have sumNonneg : 0 ≤ ∑ t : T, reserve t :=
    Finset.sum_nonneg (fun t _ ↦ (hReserve t).le)
  have Rpos : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one sumNonneg
  have hRt (t : T) : reserve t ≤ R := by
    have h : reserve t ≤ ∑ u : T, reserve u :=
      Finset.single_le_sum (f := reserve) (fun u _ ↦ (hReserve u).le) (Finset.mem_univ t)
    dsimp only [R]
    linarith only [h]
  let scalar := R * (1 + cap)
  have scalarPos : 0 < scalar := mul_pos Rpos (add_pos_of_pos_of_nonneg zero_lt_one capNonneg)
  have paidScalar (t : T) : reserve t * (1 + cap) ≤ scalar :=
    mul_le_mul_of_nonneg_right (hRt t) (add_nonneg zero_le_one capNonneg)
  refine ⟨scalar, scalarPos, R⁻¹, inv_pos.mpr Rpos, ?_, ?_⟩
  · intro t
    apply rawFloor t R⁻¹ scalar (inv_pos.mpr Rpos).le
    have h : reserve t ≤ ∑ u : T, reserve u :=
      Finset.single_le_sum (f:=reserve) (fun u _ => (hReserve u).le) (Finset.mem_univ t)
    have cut : reserve t * R⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hRt t) (inv_pos.mpr Rpos).le).trans_eq (mul_inv_cancel₀ Rpos.ne')
    calc
      _ = reserve t+reserve t*R⁻¹ := by ring
      _ ≤ R := by dsimp only [R]; linarith only [h,cut]
      _ ≤ scalar := le_mul_of_one_le_right Rpos.le (le_add_of_nonneg_right capNonneg)
  intro r m slowPrice slowOne kernelGrade N
  choose C₀ Cᵤ hC₀ hCᵤ geometry using (fun t : T ↦ geometryPrices t N (slowPrice t) (slowOne t))
  obtain ⟨Eₙ, hEₙ, highPrice⟩ :=
    exists_physicalMixedSite_demand_forcingJet_bound (κ := ℕ ⊕ ℕ) atlas kernelGrade N
  let fee (t : T) : ℝ :=
    |scalar| * C₀ t + (2 : ℝ)^N * Cᵤ t * (‖integerFeedbackStressRead stress‖ * Eₙ)
  have feeNonneg (t : T) : 0 ≤ fee t :=
    add_nonneg (mul_nonneg (abs_nonneg _) (hC₀ t))
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) (hCᵤ t))
        (mul_nonneg (norm_nonneg _) hEₙ))
  let unit : ℝ≥0 := ⟨∑ t : T, fee t, Finset.sum_nonneg (fun t _ ↦ feeNonneg t)⟩
  have paidFee (t : T) : fee t ≤ (unit : ℝ) :=
    Finset.single_le_sum (f := fee) (fun u _ ↦ feeNonneg u) (Finset.mem_univ t)
  refine ⟨unit, ?_⟩
  intro t k J _ names P _ _ _ _ _ Kθ win c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ fine
    hfine smallFine p phase wavelength standard buffer site v i D sameStress A G pol bslow fitSlow
    raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  obtain ⟨off, resp, positive⟩ := geometry t k J names P Kθ site i site.slope site.G D A G
    bslow v fitSlow raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn
    sameRead sameMask sameGuard
  have expo : p.incomingExponent + (B r).ε ≤ blockExponent r * (1 / 2 : ℝ) := by
    linarith only [standard.feedback_margin exponent, physicalFeedbackMargin_pos r]
  have fit : (v : ℝ) ≤ p.width * p.amplitude ^ (B r).ε := by
    change Real.sqrt (p.amplitude ^ blockExponent r) ≤
      p.amplitude ^ p.incomingExponent * p.amplitude ^ (B r).ε
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul p.positive.le, ← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le expo
  have high := highPrice win c s hs (B r) hgrade g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer v fit i
  have low := lowPrice win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer
  let Z := D.domain ∩ site.obs i
  have inside : Z ⊆ D.domain := fun _ hx ↦ hx.1
  have narrow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : E n → V} {fee : ℝ} (paid : ForcingJet N v D.domain D.domain f fee) :
      ForcingJet N v D.domain Z f fee :=
    ⟨paid.smooth, paid.budget.1, paid.budget.2.1, fun j hj x hx ↦ paid.budget.2.2 j hj x (inside hx)⟩
  have target : ForcingJet N v D.domain Z (chartTensorField (site.chart i) site.demand.val) Eₙ :=
    ⟨high.smooth.mono D.inside, high.budget.1.mono D.inside, high.budget.2.1,
      fun j hj x hx ↦ high.budget.2.2 j hj x hx.2⟩
  have difference := (G.table pol).zeroDifference_forcingJet_of_offset_response
    site.demand scalar N v Z inside (C₀ t) (Cᵤ t) Eₙ (narrow off) (narrow resp) target
  rw [sameStress] at difference
  refine ⟨difference.increase (paidFee t), ?_, ?_⟩
  · intro z hz a plateau
    apply positive cap scalar capNonneg (paidScalar t) z a plateau
      (D.readGlobalMeanTensor site.demand z.1)
    rw [D.readGlobalMeanTensor_eq_fixedStressRead site.demand, Function.comp_apply, sameStress]
    exact ((integerFeedbackStressRead stress).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (low i z.1 hz) (norm_nonneg _))
  · have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hδ₁ : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have hδgain : (1 : ℝ) ≤ site.δ ^ (-1 : ℝ) := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num : (-1 : ℝ) ≤ 0))
    calc
      (unit : ℝ) = (unit : ℝ) * 1 := (mul_one _).symm
      _ ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hδgain unit.property
```

The consumer must obtain `⟨scalar, scalarPos, radius, radiusPos, targetPaid, prices⟩` in that order and carry `targetPaid` with the same quote and layout. The companion theorem may project to the old API; projection must retain this witness, not call the old existential producer again. The original `1/2` density floor remains a separate required receipt.

### Fourth-order numeric leaf and the remaining order gate

These two complete numeric candidates preserve the same start and normalization `A₀ = (h^a)^(-3) * h^(-(a/32))`. Their assumptions are explicit intermediate obligations; they are not new assumptions on the desired embedding theorem.

```lean
private theorem angular_moment_entry_at {β radius cost tolerance gain:ℝ} (degree:ℕ)
    (radiusNN:0≤radius) (costNN:0≤cost) (pos:0<tolerance)
    (gap:gain<((degree+1:ℕ):ℝ)*β) :
    ∃ cap>0,cap≤1 ∧ ∀ h:ℝ,0<h→h≤cap→
      cost*(radius*h^β)^(degree+1)≤tolerance*h^gain := by
  let e:=((degree+1:ℕ):ℝ)*β
  let bill:=cost*radius^(degree+1)
  have eb:0<e-gain:=sub_pos.mpr gap
  have nn:0≤bill:=mul_nonneg costNN (pow_nonneg radiusNN _)
  have bought:=fixedSourceThreshold_spec nn eb pos
  refine ⟨min 1 (fixedSourceThreshold bill (e-gain) tolerance),
    lt_min zero_lt_one bought.1,min_le_left _ _,?_⟩
  intro h hp used
  have paid:=bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl bill nn le_rfl
  have coeff:h^(e-gain)*bill≤tolerance:=by simpa only [one_mul,mul_one,pow_one] using paid
  have split:(h^β)^(degree+1)=h^(e-gain)*h^gain:=by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1
    dsimp only [e]
    ring
  calc
    cost*(radius*h^β)^(degree+1)=(h^(e-gain)*bill)*h^gain:=by
      rw [mul_pow,split]; dsimp only [bill]; ring
    _≤tolerance*h^gain:=mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hp.le _)
```


```lean
private theorem fourth_mean_entry (a β radius Kc Kg Ka tol : ℝ) (p mesh degree : ℕ)
    (hc : 0≤Kc) (hg : 0≤Kg) (ha : 0≤Ka) (hr : 0≤radius) (ht : 0<tol)
    (gp : 1/8+3*a+a/32 < ((p+1:ℕ):ℝ)*β)
    (gm : 1/8+3*a+a/32 < ((mesh+1:ℕ):ℝ)*β)
    (ga : 1/8+3*a+a/32 < ((degree+1:ℕ):ℝ)*β) :
    ∃ cap>0,cap≤1 ∧ ∀ h:ℝ,0<h→h≤cap→
      let gain:ℝ:=1/8+3*a+a/32
      let d₁:=Real.sqrt (h^a)
      let d₂:=Real.sqrt (h^(a+2*β))
      let step:=d₂*h^β
      let A₀:=(h^a)^(-3:ℝ)*h^(-(a/32))
      let left:=((d₂/d₁)^(p+1)+(step/d₂)^(mesh+1))*Kg+Ka*(radius*h^β)^(degree+1)
      let right:=Kc*(d₂/d₁)^(p+1)
      left≤(3*tol/4)*h^gain ∧ right≤(tol/4)*h^gain ∧
        h^2*A₀*(left+right)≤tol*h^(2+1/8:ℝ) := by
  let g:ℝ:=1/8+3*a+a/32
  have quarter:0<tol/4:=by linarith
  obtain ⟨b,bp,bo,payₚ⟩:=angular_moment_entry_at (gain:=g) p zero_le_one
    (hc.trans (le_max_left Kc Kg)) quarter gp
  obtain ⟨c,cp,_,payₘ⟩:=angular_moment_entry_at (gain:=g) mesh zero_le_one hg quarter gm
  obtain ⟨f,fp,_,payₐ⟩:=angular_moment_entry_at (gain:=g) degree hr ha quarter ga
  refine ⟨min b (min c f),lt_min bp (lt_min cp fp),(min_le_left _ _).trans bo,?_⟩
  intro h hh entry gain d₁ d₂ step A₀ left right
  have dp:0<d₁:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have fp':0<d₂:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have roots:d₂=d₁*h^β:=by
    change Real.sqrt (h^(a+2*β))=Real.sqrt (h^a)*h^β
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_add hh]
    congr 1 <;> ring
  have ratio:d₂/d₁=h^β:=by rw [roots]; field_simp [dp.ne']
  have meshRatio:step/d₂=h^β:=by dsimp only [step]; field_simp [fp'.ne']
  have bp':max Kc Kg*(h^β)^(p+1)≤(tol/4)*h^gain:=by
    simpa only [one_mul] using payₚ h hh (entry.trans (min_le_left _ _))
  have cm:Kg*(h^β)^(mesh+1)≤(tol/4)*h^gain:=by
    simpa only [one_mul] using payₘ h hh (entry.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ca:=payₐ h hh (entry.trans ((min_le_right _ _).trans (min_le_right _ _)))
  change Ka*(radius*h^β)^(degree+1)≤(tol/4)*h^gain at ca
  have nonneg:0≤(h^β)^(p+1):=pow_nonneg (Real.rpow_nonneg hh.le _) _
  have gterm:Kg*(h^β)^(p+1)≤(tol/4)*h^gain:=
    (mul_le_mul_of_nonneg_right (le_max_right Kc Kg) nonneg).trans bp'
  have L:left≤(3*tol/4)*h^gain:=by
    dsimp only [left]; rw [ratio,meshRatio]; linarith only [gterm,cm,ca]
  have R:right≤(tol/4)*h^gain:=by
    dsimp only [right]; rw [ratio]
    exact (mul_le_mul_of_nonneg_right (le_max_left Kc Kg) nonneg).trans bp'
  refine ⟨L,R,?_⟩
  have restore:h^2*A₀*h^gain=h^(2+1/8:ℝ):=by
    dsimp only [A₀]
    rw [←Real.rpow_natCast h 2,←Real.rpow_mul hh.le,←Real.rpow_add hh,←Real.rpow_add hh,←Real.rpow_add hh]
    congr 1 <;> dsimp only [gain] <;> ring
  have total:left+right≤tol*h^gain:=by linarith only [L,R]
  have factor:0≤h^2*A₀:=mul_nonneg (sq_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (Real.rpow_nonneg hh.le _) _) (Real.rpow_nonneg hh.le _))
  calc
    _≤(h^2*A₀)*(tol*h^gain):=mul_le_mul_of_nonneg_left total factor
    _=tol*(h^2*A₀*h^gain):=by ring
    _=tol*h^(2+1/8:ℝ):=by rw [restore]
```

**Verified actual-order incompatibility; repair remains open.** The root and both original reuse/audit agents independently checked the source and the mathematical implication, recorded in [Issue 4 comment 7528285292](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/4#issuecomment-7528285292). At fixed `1279a9f9cf98d9d0e284a5b0f73aded0bbd8ff41` (the same relevant definitions at `2ef157e0`), let `L = nativeGridFeedbackDepth n stage` and `p = L - 520`. `PhysicalQuarticFeedbackOrders` gives `quarticFeedbackBase m L 0 = m + 2*(L+1)`. `PhysicalPrepaidGridStages.prepaidGridReturn_spec` therefore gives the first word loss `m + 2*(L+1) + 2`. The `times`/`plus`/mixed and crossed-Gram definitions in `PhysicalForcingSeedBudget.quarticSuccessiveSeedRates` propagate this nonnegative loss into `nativeGridParameterLoss ... 1`, so that inventory term is at least `p+1`, including empty label cases. `PhysicalPricedGridInputs.pricedGridParameters` uses precisely this inventory through `nativeGridFeedbackParameters`; `physicalSamplingParameters_fee` bounds that same term times `(β+η)` by `1/160`. Since `β, η > 0`, the actual elected parameters satisfy `((p+1):ℝ)*β ≤ 1/160 < 1/8+3*a+a/32`. The calibrated entry's `par = early` does not change this conclusion. Thus this actual consumer cannot discharge `gp` in the displayed numeric lemma. Shrinking `h` cannot repair the exponent mismatch. This source/mathematical check is not a native Lean acceptance result.

The following source-compatible candidates make the inventory obstruction explicit. The first two belong after `nativeGridParameterLoss_primary` in the original `PhysicalPrepaidGridStages` section (`X := E n`, with the existing `j β basis` parameters). The final numeric lemma also shows that merely using spare grades inside the old source table is insufficient: `H = m+5+3L ≤ 2*(G+2)` and `(G+2)*β ≤ 1/160` give `(Q+1)*β ≤ 1/80` whenever `Q+1 ≤ H`. They remain UNCOMPILED.

```lean
private theorem first_word_loss_le_second_seed
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : Fin 3 → ℕ) (T : Fin 3 → ℝ≥0)
    (mask : Fin 3 → ForcingSeedRate) (primary primaryCount : ForcingSeedRate)
    (cuts word mean : Fin 2 → ForcingSeedRate) (chart : Fin 2 → ℝ≥0) :
    (word 0).loss ≤ ((quarticSuccessiveSeedRates j N T mask primary primaryCount
      cuts word mean chart).1 1).loss := by
  let first := foldedPhysicalSeedRate j (N 0) (T 0) (mask 0) primary
    (ForcingSeedRate.fixed 0) (ForcingSeedRate.fixed 0) 0
  let v := (mean 0).plus (mixedActiveSeedRate 2 primaryCount (cuts 0)
    ((ForcingSeedRate.fixed (chart 0)).times (first.positiveRate.times (word 0))))
  let g := (seedGramRate (N 1) primary v).plus (seedGramRate (N 1) v primary)
  have lift (u addend : ℝ≥0) : u ≤ addend + u := le_add_of_nonneg_left (zero_le addend)
  have kept : (word 0).loss ≤ v.loss := by
    change (word 0).loss ≤ max (mean 0).loss
      ((cuts 0).loss + (2:ℝ≥0)*primaryCount.loss + (0+(first.loss+(word 0).loss)))
    exact (((lift _ _).trans (lift _ 0)).trans (lift _ _)).trans (le_max_right _ _)
  have gram : v.loss ≤ g.loss := by
    change v.loss ≤ max ((0+primary.loss)+v.loss) _
    exact (lift _ _).trans (le_max_left _ _)
  change (word 0).loss ≤ (0+(mask 1).loss) + max g.loss g.loss
  exact (((kept.trans gram).trans (le_max_left _ _)).trans (lift _ _))

private theorem nativeGridFeedbackParameters_fixed_grade_cap
    (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) (count : ℝ≥0) :
    let L := nativeGridFeedbackDepth n r
    let P := nativeGridFeedbackParameters (κ:=κ) (ι:=ι) (q:=q) (M:=M) j β basis r m R K count
    (((L-520+1:ℕ):ℝ)*P.β ≤ 1/160) := by
  intro L P
  let base := quarticFeedbackBase m L (0:Fin 3)
  let word (i : Fin 2) := (prepaidGridReturn (κ:=κ) (ι:=ι) (q:=q) (M:=M) j β basis
    (R i.castSucc) (quarticFeedbackBase m L i.castSucc) L (K.det i.castSucc)).2
  let book := prepaidGridBook (κ:=κ) (ι:=ι) (q:=q) (M:=M) j β basis m L R K count
  let inv := nativeGridParameterLoss (κ:=κ) (ι:=ι) (q:=q) (M:=M) j β basis r m R K count
  have spec : (word 0).loss = ((base+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=κ) (ι:=ι) (q:=q) (M:=M) j β basis (R 0) base L (K.det 0)).2
  have source : (word 0).loss ≤ (book.1 1).loss :=
    first_word_loss_le_second_seed j (quarticFeedbackSourceOrder m L) (fun _=>1)
      K.mask K.primary K.primaryCount (fun _=>ForcingSeedRate.fixed count) word K.mean K.chart
  rw [spec] at source
  have low : L-520+1 ≤ base+2 := by
    dsimp only [base]
    rw [(quarticFeedbackBase_values m L).1]
    omega
  have rwds : ((L-520+1:ℕ):ℝ) ≤ ((book.1 1).loss:ℝ) := by
    have bound := (show ((L-520+1:ℕ):ℝ≥0) ≤ ((base+2:ℕ):ℝ≥0) by exact_mod_cast low).trans source
    exact_mod_cast bound
  have cash : inv 1 * (P.β+P.η) ≤ 1/160 :=
    physicalSamplingParameters_fee n r Finset.univ inv (Finset.mem_univ (1 : Fin 3))
  have incl : ((book.1 1).loss:ℝ) ≤ inv 1 := by
    change _ ≤ ((1+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 1).loss:ℝ)
    exact le_add_of_nonneg_left (by positivity)
  exact (mul_le_mul (rwds.trans incl) (le_add_of_nonneg_right P.eta_pos.le)
    P.beta_pos.le ((by positivity : 0 ≤ ((book.1 1).loss:ℝ)).trans incl)).trans cash

private theorem old_source_order_beta_cap (m L Q : ℕ) {β : ℝ} (hb : 0 ≤ β)
    (fee : (((quarticFeedbackBase m L (0 : Fin 3) + 2 : ℕ) : ℝ) * β) ≤ 1 / 160)
    (hQ : Q + 1 ≤ quarticFeedbackOrder m L) : ((Q + 1 : ℕ) : ℝ) * β ≤ 1 / 80 := by
  have card : quarticFeedbackOrder m L ≤ 2 * (quarticFeedbackBase m L (0 : Fin 3) + 2) := by
    simp only [quarticFeedbackOrder,quarticFeedbackBase,Fin.val_zero,Nat.sub_zero]
    omega
  have bound : ((Q + 1 : ℕ) : ℝ) ≤ 2 * ((quarticFeedbackBase m L (0 : Fin 3) + 2 : ℕ) : ℝ) := by
    exact_mod_cast hQ.trans card
  nlinarith only [mul_le_mul_of_nonneg_right bound hb,fee]
```

The original angle order and chosen mesh can reuse their `9/8` margin once `1/8+3*a+a/32 < 9/8` is proved from the original stage bound. The fine Taylor order must be chosen after the actual sampling exponent. The [paper source](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex), blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, defines the old neutral term using a finite phase average of one actual sample, retains envelope derivatives at scale `d₁`, and chooses the late finite orders after the sampling losses. The root read these passages directly. The actual normalized target remains `−E₄₀/A₀` at scale `d₁`; the larger-width row/ground/old-demand estimates cannot replace its start. The generic scale enlargement would cost `(max 1 (w_geom/d₁))^J`, containing `h^(−a*J/640)`, and is not an early constant.

A concrete repair route keeps the original `m`, word depth `L`, loss inventory, elected `P`, scalar and angle sample. Use the already purchased angle degree, or `exists_paper_sampling_orders`, to choose `Q` with the required strict fine margin; taking a maximum with the old `p` is harmless. For `J₄ = N + Q + 5`, the same actual `Z` and `Y` returns require source observation at least `G = J₄ + 2*(L+1)`, because each existing depth-`L` solve consumes the next `L+1` input derivatives. If the current high-row interpolation supplier is used, purchase at least `G+514`. Merely taking `J₄+514` misses the two returns. This high observation order is auxiliary and must not be substituted for the actual word depth or fed back into the sampling-loss election.

The existing `PhysicalCorrectionOrderBudget.exists_correctionOrder_block` already accepts any finite source observation order while keeping the block grade, exponent, comparison price and velocity price fixed. In the original `NativePolarAxisInstallation` section, the following complete candidate elects one family at the high orders and obtains every lower observation from that same family:

```lean
private theorem elect_source_blocks_at_orders (sourceAt : ℕ → ℕ)
    (covers : ∀ r, physicalQuarticFeedbackOrder r (nativeGridFeedbackDepth n r) ≤ sourceAt r)
    (comparison velocity : ℕ → ℝ≥0) :
    ∃ B : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices B comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (B.block r) (sourceAt r)) ∧
      ∀ r t, t ≤ sourceAt r → CorrectionSourceObservation atlas (B.block r) t := by
  classical
  choose family grad eps comp vel bought using fun r : ℕ =>
    exists_correctionOrder_block atlas r (sourceAt r) (comparison r) (velocity r)
  have lower (r t : ℕ) (ht : t ≤ sourceAt r) :
      CorrectionSourceObservation atlas (family r) t :=
    fun c e hs i y hy => (bought r c e hs i y hy).lower_grade ht
  have next (r : ℕ) : (family (r+1)).grade ≤ sourceAt r := by
    rw [grad (r+1)]
    apply le_trans _ (covers r)
    dsimp only [physicalQuarticFeedbackOrder,quarticFeedbackOrder]
    omega
  let B := physicalTransferBlocksOfExitFamily atlas family grad
    (fun c e hs r i y hy => lower r (family (r+1)).grade (next r) c e hs i y hy)
  have prices : QuarticBlockPrices B comparison velocity :=
    fun r => ⟨grad r,eps r,comp r,vel r⟩
  refine ⟨B,⟨prices,?_⟩,bought,lower⟩
  exact fun c e hs r i y hy => lower r (family (r+1)).grade (next r) c e hs i y hy
```

The strengthened installation must invoke this before choosing its single `chosen` family and first analytic reference. `OriginalFeedbackRefinementAtSource` must then quantify the requested observation order between the current block grade and `sourceAt r`, and recompute the corresponding native comparison demand at that exact order. An existing `PhysicalCorrectionOrderAt` at a higher grade is not itself a valid lower-grade record, because its exit-price expression also depends on the grade. The original low-order API can project from the same strengthened result. The old generic entrance that chooses a family before `∀ parAt` cannot justify an unbounded later `Q`; a concrete calibrated entrance must fix the actual `P` and degree schedule first.

The companion template-floor and same-start supplier still has to be threaded through that same choice. The actual high-order `E₄₀` identity, its `d₁`-weighted bounds, and the positive first scalar are remaining proof obligations. These candidates repair an interface and order-of-choice problem; they do not establish a counterexample to the paper or close the final theorem.

### Weighted full-law price without an amplitude-dependent constant

Proposed arithmetic companion to the actual localized `full_matrix_integrated_paid` candidate. Its strengthened producer must additionally return `price = fullPacketLawFee ...`, justified by its explicit existing `1 + fee` construction and `integral_const_mul`. This leaf alone does not supply the non-ground full-Gram or receiver jet estimates.

```lean
private noncomputable def fullPacketLawFee (n:ℕ) (ν rate:ℝ) (q:ℕ) (m B T:ℝ) : ℝ :=
  let l := ((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let h := ((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8)))
  1+(1+m)*(T+B*l*(1+((q+1:ℕ):ℝ)*h))*(∫ y:CriticalEmbedding.E n,Real.exp (-(rate/16)*‖y‖^2))

private theorem full_packet_fee_weight (n:ℕ) (ν rate:ℝ) (q i:ℕ) {m M B T w d:ℝ}
    (hm:0≤m) (mass:m≤M) (hB:0≤B) (hT:0≤T) (hw:0<w) (one:w≤1) (hd:0≤d) :
    w^i*(fullPacketLawFee n ν rate q m (B/w^(i+(q+1))) (T/w^(i+(q+1)))*d^(q+1)) ≤
      fullPacketLawFee n ν rate q M B T * (d/w)^(q+1) := by
  let l := ((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let h := ((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8)))
  let I₀ := ∫ y:CriticalEmbedding.E n,Real.exp (-(rate/16)*‖y‖^2)
  have iNN : 0≤I₀ := integral_nonneg (fun y => (Real.exp_pos _).le)
  have lNN : 0≤l := by dsimp only [l]; positivity
  have hNN : 0≤h := by dsimp only [h]; positivity
  let v := T+B*l*(1+((q+1:ℕ):ℝ)*h)
  have vNN : 0≤v := by dsimp only [v]; positivity
  have w₁ : w^(i+(q+1))≤1 := pow_le_one₀ hw.le one
  have mm : (1+m)*v*I₀≤(1+M)*v*I₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_left mass 1) vNN) iNN
  calc
    _ = (w^(i+(q+1))+(1+m)*v*I₀)*(d/w)^(q+1) := by
      dsimp only [fullPacketLawFee,v,l,h,I₀]
      simp only [div_pow,pow_add w i (q+1)]
      field_simp [hw.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add w₁ mm) (pow_nonneg (div_nonneg hd hw.le) _)
```

For output derivative `i`, instantiate the integrated remainder with `B / w^(i+q+1)` and `T / w^(i+q+1)`. Recover each required lower-order input from the true weighted jet bound and `w ≤ 1`, then apply the displayed inequality. This keeps the final fee before the amplitude and preserves the original law mass. Dividing every derivative by a larger fixed top-grade power would lose the required derivative-specific weight.

### Next accepted step

Read the fixed-ref B05 native receipt in full, repair only an owned failure or hand the exact ancestor failure to its owner, and run the original axiom queries only when the build reaches them. Continue the three active mainline supplier edges above. No candidate in this section is counted as compiled, no old local packet is a substitute for the final theorem, and no stopping condition has been met.

---

## Historical packets and earlier scope notes

The following earlier material is preserved verbatim. Its status statements and claims apply only to their own historical commits; the active status above governs current integration.


This window supplements, without replacing, the original Stress S04a claim. Its own Issue #1 registration is [7440954569](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440954569). Baseline: a862fc21c96dc7041e485a5c4f620df6d0a19391.

The mathematical source remains 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, lines 1542–1546. The desired construction takes an actual continuous homotopy of unit sections of one Riemannian vector bundle over a compact base and constructs a continuous fiberwise isometry transporting its endpoints and their perpendicular complements.

## Current integration boundary

Eleven packets are published. The latest is
`2de2f3e8d384b3edb841d19e9eaebbd993950c5c`, with sole expected parent
`7b318b60e5a9b453e08a76d76500ca70d4e5832f` and `force=false`.
All 64 submitted files, totaling 1,573,719 UTF-8 bytes, were fetched in full
at that immutable commit and compared literally with the frozen content.
Their Git blobs and the exact owned tree delta match. Independent binary
reconstruction of 581 tree objects returns the same root tree. After three
downloaded Lean files were materialized, the same thirteen-target Lake
command passed again: 4,156 jobs in 9.048992 seconds, exit 0.
All 64 published source hashes remained unchanged. The eleven published
scopes contain 185 native axiom queries; the onto-substitution lemma has
an empty closure, and the others use only the standard Lean axioms. These
are scope query counts. The global theorem still has no proof term.

| Subsequent fixed scope | Independent native gate | Actual integration gate | Publication status at this checkpoint |
| --- | --- | --- | --- |
| UT30 and the original material comparison/extension/floor consumer | Two queries, whole-file strict attempt 03, exit 0 | Eleven targets, 56 frozen sources, 4,139 jobs, 67.874713 seconds, exit 0 | Published as `b9bee377` and fully read back |
| UT31–33, physical Fourier character, scalar density and target-independent finite sampling | Five queries including two consumers, first whole-file strict attempt, 18.964632 seconds, exit 0 | Twelve targets, 61 frozen sources, 4,152 jobs, 38.513080 seconds, exit 0 | Published as `72434fcd` and fully read back |
| UT34 and selected analytic weights / smooth sections in the actual pullback | Three queries, whole-file strict reader attempt 02, 33.809971 seconds, exit 0; first failed attempt retained | Thirteen targets, 64 frozen sources, 4,156 jobs, 74.042043 seconds, exit 0; all three earlier canonical timeouts retained | Published as `2de2f3e8` and fully read back |
| UT35–36 and the two prescribed material operator-norm consumers | Four queries, whole combined strict source and separate dual-header import, exit 0; seven earlier whole-process failures retained | Fourteen targets, 68 frozen sources, 4,160 jobs, 108.923431 seconds, exit 0 | Independently checked locally; publication and post-download gate pending |

The twelve independently checked local scopes contain 189 native queries;
the latest four have passed canonical integration and await publication.
The ninth selects the comparison before every given reference row, then
keeps the same metric extension and restricted adjoint with a global
positive physical floor. The tenth uses one finite frequency set for each
observation family and one set of sampling weights before the target fiber
and query are introduced. Different supports and the required negative
imaginary Fourier coefficient are preserved. In that fiber the displayed
sample and variation bounds still have to be supplied.

The eleventh preserves the same selected weights and proves their angular
analyticity. For given sample sections that are smooth in the slow base,
it proves the original finite coefficient sections and the identical
frequency expression smooth in the true pullback bundle along the first
projection. Its anonymous application takes the tenth witness once and
retains that expression's sample-sum identity and conditional error bound.
Pure angular analyticity does not promote slow smoothness to analyticity.

The twelfth scope adds UT35's true operator-norm continuity, UT36's
comparison of the two genuine pullback Hom atlases with material Hom,
and two prescribed-metric consumers. The combined four-query file and a
fresh import of both full headers each passed strict Lean compilation.
The same given operator and both marked samples remain in one material
fiber, measured with the same independent source and target metrics.
Their difference norm is jointly continuous and vanishes on the diagonal.
The frozen 68-source scope passed the exact fourteen-target Lake command:
4,160 jobs in 108.923431 seconds, exit 0. All selected sources agree before,
after and currently; a separately registered later source added during
the run is recorded outside this scope.

The original paper's residual target bundle is generally nontrivial; only
the named held row has the trivial target. Actual physical target metrics
are material, while the more general ninth contract permits an angularly
varying metric. The reuse notes distinguish these cases and explain why a
sample bound in its own metric cannot replace a bound in a query metric.

The original smooth onto geometric held table, physical common bounds
and angular modulus, endpoint assembly and the global theorem remain
open. The root entry defines the target proposition without a proof term.
No theorem signature is weakened to conceal those missing constructions.

## Verified first packet

The following five producer modules and their four concrete consumers passed strict Lean 4.35.0 compilation. `Checks.lean` prints the transitive axioms of all 37 public declarations exactly once; every result is exactly `propext`, `Classical.choice`, `Quot.sound`. The raw logs and matching source-hash receipts are in `verification/`; the mathematical and independent kernel review is in `AUDIT.md`.

| Module | Constructed output | Required geometric input |
| --- | --- | --- |
| `UnitSubdivision.lean` | One finite subdivision with positive inner products in every fiber | Jointly continuous unit homotopy over a compact base |
| `FiniteTransport.lean` | Ordered composition of actual rotations; inverse, naturality and true perpendicular isometric equivalence | A finite unit chain with nonzero rotation denominators |
| `BundleTransport.lean` | The actual forward and inverse total-space maps, and a homeomorphism of the endpoint perpendicular total spaces | A continuous Riemannian vector bundle and the supplied unit homotopy |
| `TwoStepBridge.lean` | Explicit normalized two-chord homotopy and continuous two-step transport | A continuous auxiliary unit avoiding the two antipodes |
| `PullbackInterval.lean` | Homotopy of actual pullback sections over the entire pulse interval | A unit homotopy on the pulse-zero slice |

The four consumers check an empty base, ordinary product-coordinate continuity, correction of an isometry from a different stabilized bundle, and a closed three-edge chain in dimension three with nontrivial action on the perpendicular plane. Relative identity requires stationarity of the whole sampled homotopy at the point; endpoint equality alone is insufficient.

The first packet was published as `f031f662a4ca2418646b3135811335f1051aa077`,
with expected parent `39fa74c5c73065ee001b42b4e853d0925110895f` and `force=false`.
All 50 submitted UTF-8 contents were read back at that immutable commit and
matched in full. The three explicit Lake targets passed both before
publication (2,899 jobs, 34.23 seconds) and after readback (2,899 jobs,
2.25 seconds). The original seven Lean files remain frozen.

`All.lean` is the first isolated producer import. `Checks.lean` also includes
the first concrete consumers and explicit axiom queries. The public
dependency graph and entry remain unchanged. The public entry currently
defines the proposed Theorem 1 as a proposition and has no proof of it.

## Verified second packet

The eight modules below have actual strict compiler successes and native
axiom queries. Their independent joint check passed for all 19 producer
declarations and four concrete consumers in `ChecksNext.lean`: 23 of 23
queries returned exactly the three standard axioms. Its eight imported
source files and eight imported objects stayed hash-identical throughout
the check. The explicit four-target Lake integration also actually passed:
3,224 jobs in 37.84 seconds. All 17 source files in the two released scopes
remained unchanged during that build. `AllNext.lean` imports only these
second-packet producers.

| Module | Actual output | Material premises and boundaries |
| --- | --- | --- |
| `TwoLineElection.lean` | One actual smooth auxiliary unit avoiding both antipodes | Compact Hausdorff boundaryless smooth base; smooth metric bundle; `dim(base)+1 < rank(fiber)`; no global frame |
| `HemisphereApproximation.lean` | Smooth unit with strictly positive pairing against the given continuous unit | Compact smooth base with corners and the actual smooth metric; no rank inequality |
| `PullbackTransport.lean` | Forward/inverse transport and perpendicular homeomorphism in the genuine pullback bundle | Supplied unit homotopy; exact relative stationarity retained |
| `RelativePullbackTransport.lean` | Full pulse isometry extending the same prescribed zero-slice operator | Genuine pullback; full operator equality on the zero slice |
| `ContinuousUnitTransport.lean` | Elect one actual isometry between arbitrary continuous unit endpoints | The two-line rank condition; no supplied auxiliary section or homotopy |
| `DimensionPulseTransport.lean` | Elect one full-pulse isometry and both actual perpendicular-space maps | Actual pullback of the smooth metric bundle; election only on its boundaryless zero slice |
| `PositivePairingSelection.lean` | Convex directional positivity, injectivity, and one neighborhood controlling all source directions | Finite source model and jointly continuous evaluation in the actual target bundle |
| `SmoothBundleIsomorphism.lean` | Smooth fiber injection, or one smooth fiber equivalence together with its same smooth inverse | Actual continuous forward evaluation; actual fiber injectivity or equivalence; compact smooth base with corners |

The last construction is qualitative: it preserves positive pairing with
the original map and hence injectivity. It does not assert isometry or a
prescribed operator-norm error. Its output is sufficient to smooth a
continuous bundle isomorphism after a completed cancellation construction.
It uses the original `Phase1.contMDiff_bundle_inverse`.

The four independent consumers address a genuine real line bundle, a
uniform positive pairing floor including the empty base, failure of norm
closeness under arbitrary positive scalar multiplication, and the actual
bijectivity of the straight segment from the original equivalence to the
same selected smooth equivalence.

The second packet was published as
`3e8dce032a5906c03f7683e16dccb92a7dda1db9`, with parent/expected SHA
`78b81fa5167c954496b28462b5d38e06a164c099` and `force=false`. All 69
submitted UTF-8 contents and Git blobs matched a complete readback at the
immutable commit. The same four explicit Lake targets then actually
passed again: 3,224 jobs in 2.900633 seconds, with all 17 released source
hashes unchanged. The raw post-readback log SHA256 is
`33a87c7f2830b7d854325c907fb3fcff009623bd26b5533125c0998b63d380e1`.

## Third packet: four producers and an independent 36-query audit

The four production sources below have actual warning-as-error successes.
`ChecksCancellation.lean` independently compiled on its first run and
queried all 32 public producer declarations plus four external consumers.
Every one of its 36 axiom closures is exactly the standard three axioms.
The four imported source hashes and the four actual imported object
hashes stayed unchanged. The explicit five-target Lake integration
actually exited 0: 3,247 jobs in 56.312874 seconds. All 23 source hashes
in the first three packet scopes remained unchanged.

| Source | Actual result | Inputs that remain explicit |
| --- | --- | --- |
| `NamedLineCancellation.lean` | One fiber equivalence to the actual perpendicular bundle and the same two total-space actions | Actual stable equivalence and its inverse; actual ambient isometry carrying the normalized named axis to the target axis |
| `ElectedLineCancellation.lean` | One unstabilized fiber equivalence and actual total-space homeomorphism, with both formulas | Two actual continuous stable splittings into one smooth reference pullback; `dim(base)+1 < rank(reference)` |
| `RieszRowSplitting.lean` | Canonical row-normalized metric dual, same split equivalence and smooth inverse total-space map | Same actual scalar row is smooth and onto; an independently specified smooth positive metric |
| `HeldRowPrefixes.lean` | Same named prefix rows, actual residual-row surjectivity and nested-kernel identity, with smoothness | Same full held table is supplied and onto; smoothness is required only for the smooth conclusions |

The external consumers test both directions of the same Riesz split and
orthogonality in the prescribed metric, zero/full row endpoints including
`q=0`, the inverse nested identification on every ambient vector and
every further scalar row, and mutually inverse maps on continuous
sections of two actual kernels. They do not assume a global frame or an
isometric initial stable map. The mathematical audit is frozen in
`AUDIT_ROW_CANCELLATION.md`.

The first three independently checked packet scopes contain 96 public
declarations and consumers. This count is not a proof count for the
global embedding theorem.

The third packet was published as
`83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5`, with parent/expected SHA
`99ded0ab9d605ecec736ac23e5939aa28d580608` and `force=false`. Its 60
complete UTF-8 contents and Git blobs all matched at that immutable
commit, and the parent/child tree difference was exactly its own 60-path
allowlist. The same five-target post-readback Lake command then actually
exited 0: 3,247 jobs in 2.234915 seconds. All 23 published source hashes
remained equal to their recorded pre-run and post-run values. This build
reused valid Lake artifacts and is not a forced clean source rebuild.

## Continuing proof nodes

`DEPENDENCIES.md` and `ROW_CANCELLATION_PLAN.md` fix the subsequent fine
interfaces before implementation. UT6 constructs a true one-line
transverse-complement equivalence by directly importing B10's published
projection algebra. UT7 elects the needed isometry and cancels two actual
stable splittings into the same pullback target. These are separate from
the fixed second packet.

UT8 constructs the canonical Riesz right inverse of a surjective scalar
row, then uses Mathlib's actual right-inverse splitting. UT9 retains the
same named coordinates in every prefix of a full held epimorphism. The
finite iteration uses these actual successive kernels with the
original restricted metric and the already published nested-kernel
identifications. The general recurrence is proved in UT14. Its complete
application to the moving and reference kernel towers passed the actual
strict check in UT16, while the manuscript's original held-surjectivity
input remains open. A condition on a supplied held map is not its existence.

Subsequent registered leaves are kept outside that fixed packet:
UT10 packages the existing inherited smooth inner product on the actual
Euclidean-model kernel; UT11 compares the kernel atlas under genuine
pullback; UT12 compares the original zero, full and successor prefix
total spaces on the same ambient vectors. UT13 pulls back the same
stable equivalence and its inverse; UT14 performs finite cancellation
of an actual split sequence; UT15 constructs the held-prefix stable
splittings from the same Riesz lifts. Each reuses the original
Foundations atlas, metric, model transport and parameter smoothness
criteria. The closed pulse interval already has a Mathlib manifold with
boundary structure; its geometric held row still needs its own proved
smoothness in the actual product model.

UT16 is registered separately to construct the full actual held/reference
kernel comparison from the original two smooth onto rows and an arbitrary
independently prescribed smooth metric. It fixes the original prefix
atlases before selecting the official metric-induced fiber norms, then
uses UT15's actual splits, UT14's finite induction and UT12's endpoint
comparisons. This application passed strict attempt 06 with one standard-
three axiom query. Its abstract indexed-family metric adapter fixes the
actual original kernel atlases before selecting the independent metric
norms. It is outside the third and fourth packet scopes.

UT17 supplies the actual Hom-pullback smoothness comparison needed to
express the same moving table and the reference row at one fixed pulse
and angle in their true material and nested-pullback bundles. Its
four-declaration source and independent import checks have both passed;
the first three axiom closures are standard-three and the onto theorem
has no axioms. It does not produce the upstream geometric smooth onto
table and is outside the fourth packet.

UT10--UT15 now each have actual strict producer successes: respectively
3, 5, 11, 1, 1 and 7 public declarations. The separate
`ChecksKernelChain.lean` audit actually passed on strict attempt 03 for
these 28 declarations and three additional consumers. All 31 queries
returned exactly the standard three axioms. The six imported sources,
their six actual objects, and the consumer source stayed unchanged.
`AllKernelChain.lean` imports only this next fixed producer scope.
Its six-target Lake integration actually exited 0: 3,269 jobs in
201.432854 seconds, with all 31 sources in the four packet scopes
unchanged. UT16--UT20 remain outside it. UT18 has actual strict
source success for its two uses of the published smoothing theorem
with an arbitrary independent continuous target metric, including the
same selected maps packaged as a total-space diffeomorphism. Its joint
independent audit belongs to the later full-kernel scope.

Three direct Astra Ultra agents only; no descendants, schedules or wake-ups. All code changes are confined to this directory. No custom axiom, admitted proof, or unchecked geometric input is permitted.

## Exact reuse

- Lean 4.35.0, compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache 2.0), already pinned by root Lake/manifest.
- globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, existing dependency only. No parallelizable or plus-one endpoint is consumed.
- CriticalEmbedding.Installation.PulseRotation: existing rotation formula, true ambient isometry, sends-held identity, orthogonal-image identity and smooth dependence. Do not duplicate these proofs.
- Mathlib.Topology.UnitInterval: exists_monotone_Icc_subset_open_cover_unitInterval.
- Mathlib.Topology.Maps.Proper.Basic: isClosedMap_fst_of_compactSpace / isClosedMap_snd_of_compactSpace.
- Mathlib topology/geometry of Riemannian bundles for fiberwise inner products, addition and scalar multiplication.
- Original Stress supported spanning sections and finite-parameter avoidance for a single common parameter; Mathlib's convex smooth-section selector for the actual halfspaces/Hom fibers.
- Original Foundations smooth bundle inverse and kernel atlas/metric/nested-kernel comparison; B10's published `TransverseComplement` and `ProjectedStableInverse` only for subsequent UT6/UT7.
- JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1 and SphereEversion 33ab3d626854a0f0f04ed5772e3102d652e96475 were inventoried against REUSE.md; no new import or source copying is needed. Their known licensing/full local-endpoint compilation boundaries remain unchanged.

An empty base is allowed. Orientation, connectedness and a global frame are not assumptions.


## Phase 2.5: same observation map and its uniform norm

This is a candidate handoff for the existing
`CriticalEmbedding/Coefficients/NativeShapeStressCoordinates.lean` Output
section. It is not a compiled theorem and does not change ownership of that
canonical path. The fixed input is `bbe2b72014f187fa928c0ee42287180e59ccef5c`.
The relevant input blobs are `20caabd7c755a5d9b4ce96d9b54d470002d6e8f0`
and `07bd3e9407e654b627bd62e9791ed59ce7385156`.
No new Lean file, build option, hypothesis, or dependency is proposed.

The map includes all ordinary paid coordinates, the last paid pulse
coordinate, and the orthogonal projection to the actual reference normal
space expressed in the same orthonormal frame. Reordering with `names`
does not change the Euclidean norm. Its exact squared norm is the sum of
the squared paid and projected weak norms; the domain product norm is
the maximum. Thus the constant 2 is independent of the frame, names,
dimensions, and all later scales. Empty ordinary or weak index types
are included.

```lean
theorem completeObservationMap_norm_le_two
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N))
    (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    ‖completeObservationMap names W b‖ ≤ 2 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let y : CriticalEmbedding.E r := b.symm (W.orthogonalProjectionOnto z.2)
  let row (i : Fin h) := (completePacketOperator names b pay weak) z i
  have ordinary (i : Fin m) :
      row (names.symm (.inl i)) = z.1 i.castSucc := by
    simp only [row,completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] <;> rfl
  have last : row (names.symm (.inr (.inl ()))) = z.1 (Fin.last m) := by
    simp only [row,completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,
      LinearMap.comp_apply,LinearMap.proj_apply] <;> rfl
  have normal (i : Fin r) : row (names.symm (.inr (.inr i))) = y i := by
    have hy : b y = W.orthogonalProjectionOnto z.2 := b.apply_symm_apply _
    simp only [row,completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,
      LinearMap.comp_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply]
    change inner ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i))
      (W.orthogonalProjectionOnto z.2) = y i
    calc
      _ = inner ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (b y) := by rw [hy]
      _ = inner ℝ ((EuclideanSpace.basisFun (Fin r) ℝ) i) y := b.inner_map_map _ _
      _ = y i := EuclideanSpace.basisFun_inner y i
  let g (j : Fin m ⊕ (Unit ⊕ Fin r)) := (row (names.symm j))^2
  have re := names.sum_comp g
  change (∑ i, g (names i)) = ∑ j, g j at re
  have re' : (∑ i, (row i)^2) = ∑ j, g j := by
    simpa only [g,names.symm_apply_apply] using re
  have square :
      ‖completeObservationMap names W b z‖^2 = ‖z.1‖^2+‖y‖^2 := by
    calc
      _ = ∑ i, (row i)^2 := EuclideanSpace.real_norm_sq_eq _
      _ = ∑ j, g j := re'
      _ = _ := by
        rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
        simp only [g,Fintype.sum_unique,ordinary,last,normal]
        rw [EuclideanSpace.real_norm_sq_eq z.1,EuclideanSpace.real_norm_sq_eq y,
          Fin.sum_univ_castSucc (fun i : Fin (m+1) => (z.1 i)^2)]
        <;> abel
  have h₁ : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h₂ : ‖y‖ ≤ ‖z‖ := calc
    ‖y‖ = ‖W.orthogonalProjectionOnto z.2‖ := b.symm.norm_map _
    _ ≤ ‖z.2‖ := W.norm_orthogonalProjectionOnto_apply_le _
    _ ≤ ‖z‖ := norm_snd_le z
  have a₁ := (sq_le_sq₀ (norm_nonneg z.1) (norm_nonneg z)).mpr h₁
  have a₂ := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg z)).mpr h₂
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (norm_nonneg z))).mp
  nlinarith only [square,a₁,a₂,sq_nonneg ‖z‖]
```

The two existing B05 consumers remain unaccepted. Their current exact
request is [7504742137](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2#issuecomment-7504742137),
at the fixed input above; no successful query is asserted here.
The prior timeout had no Lean terminal result. D101's actual error log
was read in full before the installed-election repair and this request.

The remaining mainline distinction is recorded in
[7504923216](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/3#issuecomment-7504923216).
A bound on a model kernel does not automatically pass to a nearby
physical kernel: changing the kernel projection creates an uncontrolled
off-kernel derivative term. The same-map norm bound above is one input to
the alternative full-operator estimate, which must also pay for the
derivative of the same late selected local frame. The existing
`∃ seeds, ∀ bound > 0, ∃ base ≤ bound` order permits a later ceiling,
but its application and the exact frame regularity still require proof.
Theorem 1 and the full repository gate remain open.

## Same-frame full-operator bridge: prepared owner handoff, not compiled

These are complete proof candidates for existing owner modules, preserved here while the
current required build repairs run. They have not been added to a Lean module or queried
for axioms. No new file, global frame, connectedness, orientability, nonempty assumption,
or replacement metric is introduced. The three original B05 direct agents performed
source review only. A successful source review is not a Colab acceptance.

### Current real gates and dependency order

The B05 request 7504742137 at bbe2b720 failed (7505007887): lake 29.46 s / exit 1,
no independent query. The actual blockers were InstalledPaidWindow and
RewrittenDetectorElection. D107 request 7505259618 at a1333f91 also failed
(7505345159): lake 201.89 s / exit 1, no independent query. Its entire receipt
and 1,823,574-character / 23,933-line log were read. InstalledPaidWindow really
built in 17 s; the remaining Detector 128/142 and newly reached NativeStressKernel
errors were handed to D in 7505432911 and 7505494107. D109 owns the source repairs;
B05 has not modified those paths and does not resubmit unchanged failing inputs.

D106 7505072962 at aa06cda1 did pass (7505088176): lake 10.58 s / exit 0,
independent query 6.09 s / exit 0. All 34 queried names and their order matched
its request; each had only the standard Lean axioms. This validates its eleven
listed modules, not B05's two consumers or the global theorem.

| Required step | Existing source / exact identity | Current status |
| --- | --- | --- |
| Whole-neighborhood factorization | NativeReachedPacketObservation, compare at 198–205 | Original proof contains the equality; consumer still to integrate |
| Same selected basis is smooth | NativePolarSeedElection / graph reader / actual polar operator | Complete candidate below, uncompiled |
| Uniform norm of same observation map | NativeShapeStressCoordinates | Candidate in preceding section, uncompiled |
| Positive value bound before all histories | NativeFullPacketSlowPrice / free packet periodicity | Complete candidate below, uncompiled |
| Whole derivative product estimate | Mathlib compL / clm_comp / eventual equality | Complete candidate below, uncompiled |
| Late absolute-scale payment | Same purchased seeds, original ratio and preterminal widths | Arithmetic candidate below; actual producer integration remains |

The order is essential: choose the actual successful rotation and weights, then buy P
and M on the early finite observation bodies, then choose the ratio cap and the original
seeds. Obtain a local derivative bound L for that same seed on the supplied compact
closed room cores. Only then reduce the absolute base bound, which the existing
`∃ seeds, ∀ bound > 0, ∃ base ≤ bound` interface explicitly permits. The terminal
width e satisfies e = p*τ and e ≤ base. L must not be used retroactively to select τ.

### Genuine germ, with a fixed observation anchor

At source blob 40e41f087f9c0c1efc091920b3754bdf2566ab2f, the local
`observed` uses the fixed anchor x = inv(point y). The original `compare v hv`
proves the equality for that same observed function at every nearby v, not
just equality of its kernel. After `op` is defined, the missing input is exactly:

```lean
have hfactor : model =ᶠ[𝓝 y]
    (fun v => (completeObservationMap names (Nrm (inv (point v)))
      (basis (inv (point v)))).comp (observed v)) :=
  (op.mem_nhds hy).mono fun v hv => (compare v hv).1
```

The existing public head need not be weakened or replaced. A consumer can also
call the public factorization at each v and use centeredShapeObservation_named
with the center anchor and the moving anchor to identify the same named operator.
The tensor-coordinate join depends on fixed j,b,c. Only the actual moving output
map T_B must be differentiated; replacing it by the constant T_B(y) on a neighborhood
would discard a real derivative term.

### Whole operator derivative estimate

Use in an existing owner namespace with the ordinary real calculus imports.
This takes a full neighborhood equality and bounds the entire nested CLM norm.
The fixed Mathlib inputs are CompCLM.clm_comp, Congr.congr_of_eventuallyEq and
ContinuousLinearMap.opNorm_le_bound, at mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

```lean
private theorem observed_composition_fderiv_error
    {X S O N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup O] [NormedSpace ℝ O]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    (T : X → O →L[ℝ] N) (G : X → S →L[ℝ] O) (F : X → S →L[ℝ] N)
    (x : X) (fast : X →L[ℝ] (S →L[ℝ] O)) (α β M : ℝ)
    (hFG : ∀ᶠ z in 𝓝 x, F z = (T z).comp (G z))
    (hT : DifferentiableAt ℝ T x) (hG : DifferentiableAt ℝ G x)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hTx : ‖T x‖ ≤ 2)
    (hfast : ∀ v, ‖(fderiv ℝ G x) v - fast v‖ ≤ α * ‖v‖)
    (hdT : ‖fderiv ℝ T x‖ ≤ β) (hGx : ‖G x‖ ≤ M) :
    ‖fderiv ℝ F x - ((ContinuousLinearMap.compL ℝ S O N) (T x)).comp fast‖ ≤
      2 * α + β * M := by
  let B := ContinuousLinearMap.compL ℝ S O N
  have hF := (hT.hasFDerivAt.clm_comp hG.hasFDerivAt).congr_of_eventuallyEq
    (show F =ᶠ[𝓝 x] (fun z => (T z).comp (G z)) from hFG)
  have split (v : X) : ((fderiv ℝ F x - (B (T x)).comp fast) v) =
      (T x).comp ((fderiv ℝ G x) v - fast v) +
        ((fderiv ℝ T x) v).comp (G x) := by
    rw [hF.fderiv]
    change (T x).comp ((fderiv ℝ G x) v) +
      ((fderiv ℝ T x) v).comp (G x) - (T x).comp (fast v) = _
    rw [ContinuousLinearMap.comp_sub]
    abel
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg (by norm_num) hα) (mul_nonneg hβ hM))
  intro v
  rw [split v]
  have ht : ‖(fderiv ℝ T x) v‖ ≤ β * ‖v‖ :=
    ((fderiv ℝ T x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hdT (norm_nonneg v))
  have h₁ : ‖(T x).comp ((fderiv ℝ G x) v - fast v)‖ ≤ 2 * (α * ‖v‖) :=
    ((T x).opNorm_comp_le _).trans
      (mul_le_mul hTx (hfast v) (norm_nonneg _) (by norm_num))
  have h₂ : ‖((fderiv ℝ T x) v).comp (G x)‖ ≤ (β * ‖v‖) * M :=
    (((fderiv ℝ T x) v).opNorm_comp_le _).trans
      (mul_le_mul ht hGx (norm_nonneg (G x)) (mul_nonneg hβ (norm_nonneg v)))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
```

### Same original polar basis, without reselecting it

Candidate for the existing NativePolarSeedElection namespace, using its exact local
notation and OriginalPolarSeeds arguments (blob 9987e9311a21505f47a326a580d7a3ceae579c21).
The existing seed record by itself does not store hf or hiRef; these original
reference-map hypotheses are therefore explicit and must come from the same producer.
The input projection is essential: the polar map is an isometry on the reference
normal space, not on the whole ambient space. Its second projection is removed
using the existing projection-of-a-member lemma. No ambient isometry is assumed.

```lean
private theorem originalPolarBasisColumn_adjoint
    (seeds : OriginalPolarSeeds D raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names)
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (a : M) (i : Rest) :
    let J := inventoryGraphCoordinates D h₇
    let L := Reference.graphLeft (2*n-1) (D.beforePulse+1)
    let N := normalSpace (I:=IM) u
    let P (x : M) : Amb →L[ℝ] Tgt := J.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (L.toContinuousLinearMap.comp ((actualPolarOperator (N x).starProjection
        (Nrm x).starProjection).comp (Nrm x).starProjection))
    let k := names.symm (.inr (.inr i))
    let c (x : M) := (seeds.critical a x ((EuclideanSpace.basisFun (Fin q) ℝ) k)).val
    let v (x : M) := seeds.basis a x ((EuclideanSpace.basisFun Rest ℝ) i)
    (∀ x,(P x).adjoint (c x)=(v x).val) ∧
      ContMDiffOn IM 𝓘(ℝ,Amb) ∞ (fun x=>(v x).val)
        (referencePolarPatch f (rooms.frame a)) := by
  intro J L N P k c v
  let T (x : M) := actualNormalPolarEquiv (N x) (Nrm x) (door x)
  have hc (x : M) : c x = J (L ((T x (v x)).val)) := by
    change (seeds.critical a x ((EuclideanSpace.basisFun (Fin q) ℝ)
      (names.symm (.inr (.inr i))))).val = _
    rw [seeds.critical_read, seeds.horizontal_read, graphRegisteredResidual_apply] <;> rfl
  have hp (x : M) (w : Amb) :
      P x w = J (L ((T x ((Nrm x).orthogonalProjectionOnto w)).val)) := by
    let t : Nrm x := (Nrm x).orthogonalProjectionOnto w
    change J (L (actualPolarOperator (N x).starProjection (Nrm x).starProjection
      (t : Amb))) = J (L ((T x t).val))
    rw [← actualNormalPolarEquiv_operator (N x) (Nrm x) (door x)]
    change J (L ((T x ((Nrm x).orthogonalProjectionOnto (t : Amb))).val)) =
      J (L ((T x t).val))
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have heq (x : M) : (P x).adjoint (c x) = (v x).val := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, hc, hp, J.inner_map_map, L.inner_map_map]
    change inner ℝ (T x (v x)) (T x ((Nrm x).orthogonalProjectionOnto w)) = _
    rw [(T x).inner_map_map]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := Nrm x) (v x) w
  let O := referencePolarPatch f (rooms.frame a)
  have hN : ContMDiffOn IM 𝓘(ℝ,Amb →L[ℝ] Amb) ∞
      (fun x => (Nrm x).starProjection) O :=
    (smooth_immersion_normal_projection (I:=IM) f hf hiRef).contMDiffOn
  have hR : ContMDiffOn IM 𝓘(ℝ,Amb →L[ℝ] Amb) ∞
      (fun x => actualPolarOperator (N x).starProjection (Nrm x).starProjection) O :=
    contMDiffOn_actualPolarOperator IM _ _ O
      (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn hN (fun x _ => door x)
  have hP : ContMDiffOn IM 𝓘(ℝ,Amb →L[ℝ] Tgt) ∞ P O :=
    (contMDiffOn_const (c:=J.toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp
      ((contMDiffOn_const (c:=L.toContinuousLinearMap)).clm_comp (hR.clm_comp hN))
  let adj := ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Amb) (F:=Tgt)
  let adjR : (Amb →L[ℝ] Tgt) →L[ℝ] (Tgt →L[ℝ] Amb) :=
    { toFun := fun A => adj A
      map_add' := fun A B => map_add adj A B
      map_smul' := fun t A => by simpa using (map_smulₛₗ adj t A)
      cont := adj.continuous }
  have hAdj : ContMDiffOn IM 𝓘(ℝ,Tgt →L[ℝ] Amb) ∞ (fun x => (P x).adjoint) O :=
    adjR.contMDiff.comp_contMDiffOn hP
  exact ⟨heq,(hAdj.clm_apply (seeds.regular a k)).congr (fun x _ => (heq x).symm)⟩
```

Finite reconstruction of the completeObservationMap from these same basis columns,
the paid coordinate projections and the smooth normal projection supplies the local
operator smoothness. Its derivative is bounded on the actual closed room cores,
which lie inside the original open polar patches; boundary points are retained.
This reconstruction and the derivative-bound consumer remain integration obligations.

### Uniform original packet value before base or history

Candidate appended inside the existing NativeFullPacketSlowPrice namespace, using
its existing local notation. Its source blob is 209a70695d61059c14fbb076467d04c6b5ddc543;
NativeFreePulsePacket is b77fc00054ec6d044bd2e1a27ab4459cd7f4c721. A generic fixed J
is passed because the concrete joinPacketOperators is defined downstream, so this
choice creates no reverse import. At the call site J is exactly the original join₀.
The compact time interval covers all real incoming pulse times using the whole-packet
2π period. No globally continuous angular principal-value selection is asserted.

```lean
include hw in
theorem originalHistoryPacket_anchor_value_bound
    {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (J : Val →L[ℝ] Z₀)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol)
    (K : Set M) (hK : IsCompact K) (sub : K ⊆ chart.source) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (N : ℕ) (data : Recipe M D.beforePulse 4), data.weight = w →
      ∀ (cols : InitialColumns M N D.beforePulse 4)
        (F : M → CriticalEmbedding.E N) (st : State M N)
        (valid : cols.Valid (n := n) data F)
        (carry : Carries (n := n) F st) (rp : Scale) (s : ℝ) (x : M), x ∈ K →
        ‖J (actual data cols F st valid carry rp (chart x)
          (centeredMaterialAngle Φ s x))‖ ≤ M₀ := by
  let box : Set Host :=
    (chart '' K) ×ˢ (Metric.closedBall (0 : Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have imageCompact :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := IM) c).mono sub)
  have boxCompact : IsCompact box :=
    imageCompact.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have imageInside : chart '' K ⊆ chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact chart.map_source (sub hx)
  have inside : box ⊆ chart.target ×ˢ (univ : Set (Vel × ℝ)) :=
    fun y hy => ⟨imageInside hy.1, mem_univ _⟩
  have sm := freeMaterialPacket_smooth b D raw z m ρ sf θ d ds ε δ C code
    w hw radius B spray q c smooth hf hd hflag hsite hs
  have per := freeMaterialPacket_periodic b D raw z m ρ sf θ d ds ε δ C code
    w hw radius B spray q c
  have valCont : ContinuousOn (fun y : Host => ‖J (packet y)‖) box :=
    (J.continuous.comp_continuousOn (sm.continuousOn.mono inside)).norm
  obtain ⟨bound, hb⟩ := boxCompact.bddAbove_image valCont
  refine ⟨max 1 bound, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro N data weightEq cols F st valid carry rp s x hx
  let u := chart x
  let a := centeredMaterialAngle Φ s x
  let t : ℝ := (rp : ℝ)⁻¹ * data.pulsePhase (chart.symm u)
  let t₀ := (t : Real.Angle).toReal
  have same : (t : Real.Angle) = (t₀ : Real.Angle) :=
    (Real.Angle.coe_toReal _).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp same
  have repr : t = t₀ + (k : ℝ) * (2 * Real.pi) := by
    rw [mul_comm (k : ℝ) (2 * Real.pi)]
    linarith only [hk]
  have here : (u, a, t₀) ∈ box := by
    refine ⟨⟨x, hx, rfl⟩, ?_, (Real.Angle.neg_pi_lt_toReal _).le,
      Real.Angle.toReal_le_pi _⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (centeredMaterialAngle_bound Φ s x)
  have read := freeMaterialPacket_on_history b D raw z m ρ sf θ d ds ε δ C code
    w hw radius B spray q c data cols F st valid carry rp weightEq u a
  change packet (u, a, t) = actual data cols F st valid carry rp u a at read
  have cycle : packet (u, a, t) = packet (u, a, t₀) := by
    calc
      packet (u, a, t) = packet (u, a, t₀ + (k : ℝ) * (2 * Real.pi)) :=
        congrArg (fun v : ℝ => packet (u, a, v)) repr
      _ = packet (u, a, t₀) := (per u a).int_mul k t₀
  calc
    ‖J (actual data cols F st valid carry rp u a)‖ = ‖J (packet (u, a, t₀))‖ :=
      congrArg (fun v : Val => ‖J v‖) (read.symm.trans cycle)
    _ ≤ bound := hb ⟨(u, a, t₀), here, rfl⟩
    _ ≤ max 1 bound := le_max_right _ _
```

At the actual anchor, chart.left_inv, sub_self, smul_zero and add_zero identify the
original centeredShapeObservation with this bound. M₀ is positive even for an empty
compact body. The theorem has no requirement that the later pulsePhase equal a fixed
ψ, because it already covers all real times. The derivative price still separately
uses the same actual solved pulse phase and its smoothness.

### Payment of the frame derivative at the late absolute scale

For the normalized chart, the composition estimate has α = P*(e+e/p), β = e*L,
and e/p = τ. Buy the early ratio cap ρ/(32*(1+P)). After the same basis is chosen,
use the late base bound min(ρ/(32*(1+P)), ρ/(8*(1+L*M))). The following pure scalar
candidate retains both parts of the full operator cost. Positive ρ is needed to
choose the caps in the producer, although the inequality itself uses only the
explicit assumptions below.

```lean
private theorem same_frame_late_scale_budget
    (P L M τ e ρ : ℝ) (hP : 0 < P) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hτ0 : 0 ≤ τ) (he0 : 0 ≤ e)
    (hτ : τ ≤ ρ / (32 * (1 + P)))
    (he : e ≤ min (ρ / (32 * (1 + P))) (ρ / (8 * (1 + L * M)))) :
    2 * P * (e + τ) + e * L * M ≤ ρ / 4 := by
  obtain ⟨heP, heLM⟩ := le_min_iff.mp he
  have hp : 0 < 32 * (1 + P) := by positivity
  have hm : 0 < 8 * (1 + L * M) := by positivity
  have ht' := (le_div_iff₀ hp).mp hτ
  have he' := (le_div_iff₀ hp).mp heP
  have hm' := (le_div_iff₀ hm).mp heLM
  nlinarith only [ht', he', hm', hτ0, he0]
```

The next exact identity is the zero-order equality between the same model and its
frozen free packet at the actual principal angle and actual pulse time. The scalar
angular derivative must then be identified with physicalFastCovector on every
original stress tensor, before the genuine Gaussian contractions and right/kernel
witnesses are used. These remain explicit integration work. No equality of matrices
in different tangent frames, no transfer from a model kernel to a physical kernel,
and no unconditional global theorem is claimed by these candidates.

D109 subsequently published the actual ancestor repairs at
`90a9850448ed20c864421265ca2d0b654cbc8d7e`, without modifying either B05 Lean
consumer. Its new full mainline request is pending; publication alone does not
validate the repairs. The next B05 two-target gate must use these changed inputs.
