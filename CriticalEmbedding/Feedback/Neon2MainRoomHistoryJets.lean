import CriticalEmbedding.Feedback.Neon2MainRoomWhitenedCutJets

/-!
# Zero-`Coefficients/` Grade-Matched History Jets (`Neon2MainRoomHistoryJets`)

Pure zero-`Coefficients/` module combining `Neon2MainRoomWhitenedCutJets` with
`exists_canonicalCarrierRightInverse_jet_bound` and `exists_normalizedCoefficients_gradeMatched_jet_bound`
to deliver BOTH `GradedCoefficients` AND unit-space `JetBudget Q_quad ⟨1, one_pos⟩` of `fs`
(`≤ C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Matrix MvPolynomial Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ComplexOrder MatrixOrder ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets

private lemma eucl_sum_apply {𝕜 I α : Type*} [RCLike 𝕜] [Fintype I]
    (s : Finset α) (f : α → EuclideanSpace 𝕜 I) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private local instance rhjCokOpNorm {n : ℕ} :
    NormedAddCommGroup (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rhjCokOpSpace {n : ℕ} :
    NormedSpace ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
private local instance rhjCokBasisCLMNorm {n : ℕ} :
    NormedAddCommGroup (ℂ →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rhjCokReadCLMNorm {n : ℕ} :
    NormedAddCommGroup ((EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomWhitenedCutJets

local notation "Pos" => {s : ℝ // 0 < s}

private lemma iteratedFDeriv_comp_clm_right_at
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) {f : E₂ → F} {x : E₁} {k : ℕ}
    (hf : ContDiffAt ℝ ∞ f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ : Fin k => L) := by
  obtain ⟨nbhd, nearby, reg⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O, hO, openO, pointO⟩ := _root_.mem_nhds_iff.mp nearby
  have openU : IsOpen (L ⁻¹' O) := openO.preimage L.continuous
  have pointU : x ∈ L ⁻¹' O := pointO
  have chain := L.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointO (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain

/-! ## Section 2: `canonicalCarrierRightInverse` `JetBudget` (`M_R`) & Grade-Matched History Jets -/

section HistoryGradeMatchedJets

private theorem exists_compact_pullback_jetBudget {E_dom P Y : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : ℕ) {W K : Set P} (hOpenW : IsOpen W) (hCompK : IsCompact K) (hKW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W) (L : ℝ) (hL : 1 ≤ L) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (w : Pos) {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ raw : E_dom → P,
      ContDiffOn ℝ ∞ raw Ω → MapsTo raw Ω W → MapsTo raw Z K →
      JetBudget N w Ω Z raw L →
      JetBudget N w Ω Z (g ∘ raw) fee := by
  have hContSum : ContinuousOn (fun p : P => ∑ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j g p‖) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.norm ?_
    intro p hp
    exact ((hg.contDiffAt (hOpenW.mem_nhds (hKW hp))).iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M_g, hMg⟩ := hCompK.exists_bound_of_continuousOn hContSum
  let C_g : ℝ := max 0 M_g
  have hCg0 : 0 ≤ C_g := le_max_left _ _
  let fee : ℝ := (N.factorial : ℝ) * C_g * L ^ N
  refine ⟨fee, by dsimp only [fee]; positivity, ?_⟩
  intro w Ω Z opΩ hZΩ raw hRawSm hRawW hRawK hRawJet
  have hCompSm : ContDiffOn ℝ ∞ (g ∘ raw) Ω := hg.comp hRawSm hRawW
  refine ⟨hCompSm.of_le (by simp), by dsimp only [fee]; positivity, fun j hj x hx => ?_⟩
  have hOut (l : ℕ) (hl : l ≤ j) : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ C_g := by
    have h1 : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ :=
      Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m g (raw x)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hj)))
    have h2 : ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ ≤ M_g :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hMg (raw x) (hRawK hx))
    exact (h1.trans h2).trans (le_max_right 0 M_g)
  have hIn (l : ℕ) (hl1 : 1 ≤ l) (hlj : l ≤ j) :
      ‖iteratedFDeriv ℝ l raw x‖ ≤ (L * (w : ℝ)⁻¹) ^ l := by
    have h1 := hRawJet.2.2 l (hlj.trans hj) x hx
    have h2 : ‖iteratedFDeriv ℝ l raw x‖ ≤ L * ((w : ℝ)⁻¹) ^ l := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos w.property l), mul_comm]
      exact h1
    have hLpow : L ≤ L ^ l := by simpa only [pow_one] using pow_le_pow_right₀ hL hl1
    rw [mul_pow]
    exact h2.trans (mul_le_mul_of_nonneg_right hLpow (pow_nonneg (inv_nonneg.mpr w.property.le) l))
  have hChDirect := norm_iteratedFDerivWithin_comp_le hg hRawSm (n := j) (by simp)
    hOpenW.uniqueDiffOn opΩ.uniqueDiffOn hRawW (hZΩ hx)
    (fun l hl => by
      rw [iteratedFDerivWithin_of_isOpen l hOpenW (hRawW (hZΩ hx))]
      exact hOut l hl)
    (fun l hl1 hlj => by
      rw [iteratedFDerivWithin_of_isOpen l opΩ (hZΩ hx)]
      exact hIn l hl1 hlj)
  rw [iteratedFDerivWithin_of_isOpen j opΩ (hZΩ hx), mul_pow, inv_pow] at hChDirect
  have hFac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hPowL : L ^ j ≤ L ^ N := pow_le_pow_right₀ hL hj
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g ∘ raw) x‖
        ≤ (w : ℝ) ^ j * ((j.factorial : ℝ) * C_g * (L ^ j * ((w : ℝ) ^ j)⁻¹)) :=
          mul_le_mul_of_nonneg_left hChDirect (pow_nonneg w.property.le j)
    _ = (j.factorial : ℝ) * C_g * L ^ j := by field_simp [(pow_pos w.property j).ne']
    _ ≤ (N.factorial : ℝ) * C_g * L ^ N := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hFac hCg0) hPowL (by positivity) (by positivity)

variable {n : ℕ}

private def cokGramOp (M : Matrix (Fin n) (Fin n) ℂ) (L : Matrix (Fin 2) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => ∑ j : Fin n, carrierCokernelGram M L i j * v j)
      map_add' := fun v₁ v₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i; simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

private lemma cokGramOp_inv_entry {M : Matrix (Fin n) (Fin n) ℂ} {L : Matrix (Fin 2) (Fin n) ℂ}
    {c_cok : ℝ} (hc : 0 < c_cok)
    (hLow : ∀ v : EuclideanSpace ℂ (Fin n),
      c_cok * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ carrierCokernelGram M L *ᵥ (fun j => v j)).re) :
    (cokGramOp M L).IsInvertible ∧ ‖(cokGramOp M L).inverse‖ ≤ c_cok⁻¹ ∧
    ∀ i k : Fin n, (carrierCokernelGram M L)⁻¹ i k =
      ((cokGramOp M L).inverse (EuclideanSpace.single k (1 : ℂ))) i := by
  have hCoerc (v : EuclideanSpace ℂ (Fin n)) : c_cok * ‖v‖ ≤ ‖cokGramOp M L v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hEq : inner ℂ v (cokGramOp M L v) =
          star (fun j => v j) ⬝ᵥ carrierCokernelGram M L *ᵥ (fun j => v j) := by
        simp only [PiLp.inner_apply, cokGramOp, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.inner_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hInn : (star (fun j => v j) ⬝ᵥ carrierCokernelGram M L *ᵥ (fun j => v j)).re ≤
          ‖v‖ * ‖cokGramOp M L v‖ := by
        rw [← hEq]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm v (cokGramOp M L v))
      have hSq := (hLow v).trans hInn
      exact le_of_mul_le_mul_right (by calc
        c_cok * ‖v‖ * ‖v‖ = c_cok * ‖v‖ ^ 2 := by ring
        _ ≤ ‖v‖ * ‖cokGramOp M L v‖ := hSq
        _ = ‖cokGramOp M L v‖ * ‖v‖ := mul_comm _ _) hvPos
  have hInj : Function.Injective (cokGramOp M L) := fun v₁ v₂ h => by
    have h0 := hCoerc (v₁ - v₂)
    rw [map_sub, h, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)))
  let eLin : EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearEquiv.ofBijective (cokGramOp M L).toLinearMap ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  let R_inv : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    eLin.symm.toLinearMap.toContinuousLinearMap
  have hInv : (cokGramOp M L).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse
      (ContinuousLinearMap.ext (f := (cokGramOp M L).comp R_inv)
        (g := ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))) fun w => eLin.apply_symm_apply w)
      (ContinuousLinearMap.ext (f := R_inv.comp (cokGramOp M L))
        (g := ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))) fun w => eLin.symm_apply_apply w)
  have hNorm : ‖(cokGramOp M L).inverse‖ ≤ c_cok⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun w => by
      have h1 := hCoerc ((cokGramOp M L).inverse w)
      rw [hInv.self_apply_inverse] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  have hDetNe : (carrierCokernelGram M L).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvNe, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have hw0 : cokGramOp M L w = 0 := by ext i; exact congrFun hv0 i
    have hEq0 : w = 0 := by have := congrArg (cokGramOp M L).inverse hw0; rwa [hInv.inverse_apply_self, map_zero] at this
    exact hvNe (funext fun i => congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) hEq0)
  have hMulInv : carrierCokernelGram M L * (carrierCokernelGram M L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetNe)
  refine ⟨hInv, hNorm, fun i k => ?_⟩
  let colK : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => (carrierCokernelGram M L)⁻¹ j k)
  have hApply : cokGramOp M L colK = EuclideanSpace.single k (1 : ℂ) := by
    ext j
    have hEntry := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A j k) hMulInv
    change (carrierCokernelGram M L *ᵥ (fun l => (carrierCokernelGram M L)⁻¹ l k)) j =
      Pi.single (M := fun _ : Fin n => ℂ) k (1 : ℂ) j
    rw [Pi.single_apply]
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm] using hEntry
  have hBack : colK = (cokGramOp M L).inverse (EuclideanSpace.single k (1 : ℂ)) := by
    rw [← hApply, hInv.inverse_apply_self]
  exact congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) hBack

/-- **Pure Stage-A `JetBudget` for `canonicalCarrierRightInverse M L`** from uniform cokernel floor `c_cok > 0`! -/
theorem exists_canonicalCarrierRightInverse_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n K : ℕ) (M_M M_L c_cok : ℝ) (hMM : 0 ≤ M_M) (hML : 0 ≤ M_L) (hc : 0 < c_cok) :
    ∃ M_R : ℝ, 0 ≤ M_R ∧
      ∀ {Ω : Set E_dom} (opΩ : IsOpen Ω) (w : Pos)
        (M : E_dom → Matrix (Fin n) (Fin n) ℂ) (L : E_dom → Matrix (Fin 2) (Fin n) ℂ),
        (∀ a l, ContDiffOn ℝ ∞ (fun x => M x a l) Ω) →
        (∀ a l, ContDiffOn ℝ ∞ (fun x => L x a l) Ω) →
        (∀ a l, JetBudget K w Ω Ω (fun x => M x a l) M_M) →
        (∀ a l, JetBudget K w Ω Ω (fun x => L x a l) M_L) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin n),
          c_cok * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ carrierCokernelGram (M x) (L x) *ᵥ (fun j => v j)).re) →
        ∀ a l : Fin n, JetBudget K w Ω Ω (fun x => canonicalCarrierRightInverse (M x) (L x) a l) M_R := by
  let M_gram : ℝ := (n : ℝ) * ((2 : ℝ) ^ K * M_M * M_M) + (2 : ℝ) * ((2 : ℝ) ^ K * M_L * M_L)
  let M_op : ℝ := (n : ℝ) ^ 2 * M_gram
  let M_inv : ℝ := resolventJetCoeff (c_cok⁻¹ * M_op) K * c_cok⁻¹
  let M_R : ℝ := (n : ℝ) * ((2 : ℝ) ^ K * M_M * M_inv)
  have hRes0 : 0 ≤ resolventJetCoeff (c_cok⁻¹ * M_op) K := zero_le_one.trans (resolventJetCoeff_ge_one _ _)
  refine ⟨M_R, by dsimp only [M_R, M_inv, M_op, M_gram]; positivity, ?_⟩
  intro Ω opΩ w M L hMsm hLsm hMjet hLjet hLow a l
  have hConj {f : E_dom → ℂ} {B : ℝ} (hf : JetBudget K w Ω Ω f B) :
      JetBudget K w Ω Ω (fun x => star (f x)) B := by
    have h1 := jetBudget_clm opΩ Subset.rfl Complex.conjCLE.toContinuousLinearMap hf
    have hNorm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    exact jetBudget_increase h1 ((mul_le_mul_of_nonneg_right hNorm hf.2.1).trans_eq (one_mul B))
  have hGramEntry (i k : Fin n) :
      JetBudget K w Ω Ω (fun x => carrierCokernelGram (M x) (L x) i k) M_gram := by
    have h1 := jetBudget_sum opΩ Subset.rfl Finset.univ
      (fun r x => M x i r * star (M x k r)) (fun _ => (2 : ℝ) ^ K * M_M * M_M)
      fun r _ => JetBudget.bilinear opΩ Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hMjet i r) (hConj (hMjet k r))
    have h2 := jetBudget_sum opΩ Subset.rfl Finset.univ
      (fun r x => star (L x r i) * L x r k) (fun _ => (2 : ℝ) ^ K * M_L * M_L)
      fun r _ => JetBudget.bilinear opΩ Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hConj (hLjet r i)) (hLjet r k)
    refine jetBudget_congr opΩ Subset.rfl (jetBudget_add opΩ Subset.rfl
      (jetBudget_increase h1 (le_of_eq (by simp [nsmul_eq_mul])))
      (jetBudget_increase h2 (le_of_eq (by simp [nsmul_eq_mul])))) fun x _ => ?_
    simp [carrierCokernelGram, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- Assemble `cokGramOp (M x) (L x)` as a sum of `n²` rank-1 CLMs `E_{i, k}` (`‖E_{i, k}‖ ≤ 1`)
  let basisCLM (i k : Fin n) : ℂ →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => LinearMap.toContinuousLinearMap
          { toFun := fun v => EuclideanSpace.single i (z * v k)
            map_add' := fun v₁ v₂ => by ext r; simp [EuclideanSpace.single, PiLp.single_apply, mul_add]; split_ifs <;> simp
            map_smul' := fun c v => by
              ext r; simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply]
              by_cases hri : r = i <;> simp [hri, EuclideanSpace.single, PiLp.single_apply, mul_left_comm] }
        map_add' := fun z₁ z₂ => by
          apply ContinuousLinearMap.ext; intro v; ext r
          by_cases hri : r = i <;> simp [hri, EuclideanSpace.single, PiLp.single_apply, add_mul]
        map_smul' := fun c z => by
          apply ContinuousLinearMap.ext; intro v; ext r
          by_cases hri : r = i <;> simp [hri, EuclideanSpace.single, PiLp.single_apply, Complex.real_smul, mul_assoc] }
  have hBasisNorm (i k : Fin n) : ‖basisCLM i k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v => ?_
      change ‖EuclideanSpace.single i (z * v k)‖ ≤ ‖z‖ * ‖v‖
      rw [show ‖EuclideanSpace.single i (z * v k)‖ = ‖z * v k‖ by simp [EuclideanSpace.single, PiLp.norm_single], norm_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v k) (norm_nonneg z)
  have hOpEq (x : E_dom) : cokGramOp (M x) (L x) =
      ∑ ik : Fin n × Fin n, basisCLM ik.1 ik.2 (carrierCokernelGram (M x) (L x) ik.1 ik.2) := by
    apply ContinuousLinearMap.ext; intro v; ext i
    rw [_root_.sum_apply]
    change ∑ k : Fin n, carrierCokernelGram (M x) (L x) i k * v k =
      (∑ ik : Fin n × Fin n, EuclideanSpace.single ik.1 (carrierCokernelGram (M x) (L x) ik.1 ik.2 * v ik.2)) i
    rw [Fintype.sum_prod_type]
    simp only [eucl_sum_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hOpSm : ContDiffOn ℝ ∞ (fun x => cokGramOp (M x) (L x)) Ω := by
    have h1 : ContDiffOn ℝ ∞ (fun x => ∑ ik : Fin n × Fin n,
        basisCLM ik.1 ik.2 (carrierCokernelGram (M x) (L x) ik.1 ik.2)) Ω :=
      ContDiffOn.sum fun ik _ => (basisCLM ik.1 ik.2).contDiff.comp_contDiffOn (by
        have hM' : ∀ r, ContDiffOn ℝ ∞ (fun x => star (M x ik.2 r)) Ω := fun r =>
          Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hMsm ik.2 r)
        have hL' : ∀ r, ContDiffOn ℝ ∞ (fun x => star (L x r ik.1)) Ω := fun r =>
          Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hLsm r ik.1)
        have hSum : ContDiffOn ℝ ∞ (fun x =>
            (∑ r : Fin n, M x ik.1 r * star (M x ik.2 r)) +
            (∑ r : Fin 2, star (L x r ik.1) * L x r ik.2)) Ω :=
          (ContDiffOn.sum (s := Finset.univ) fun r _ => (hMsm ik.1 r).mul (hM' r)).add
            (ContDiffOn.sum (s := Finset.univ) fun r _ => (hL' r).mul (hLsm r ik.2))
        exact hSum.congr fun x _ => by
          simp [carrierCokernelGram, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply])
    exact h1.congr fun x _ => hOpEq x
  have hOpJet : JetBudget K w Ω Ω (fun x => cokGramOp (M x) (L x)) M_op := by
    have hS := jetBudget_sum opΩ Subset.rfl Finset.univ
      (fun (ik : Fin n × Fin n) x => basisCLM ik.1 ik.2 (carrierCokernelGram (M x) (L x) ik.1 ik.2))
      (fun _ => M_gram) fun ik _ =>
        jetBudget_increase (jetBudget_clm opΩ Subset.rfl (basisCLM ik.1 ik.2) (hGramEntry ik.1 ik.2))
          ((mul_le_mul_of_nonneg_right (hBasisNorm ik.1 ik.2) (by dsimp only [M_gram]; positivity)).trans_eq (one_mul _))
    refine jetBudget_congr opΩ Subset.rfl (jetBudget_increase hS (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, M_op, sq]))) fun x _ => (hOpEq x).symm
  obtain ⟨hInvSm, hInvWJB⟩ := iteratedFDeriv_resolvent_bound opΩ Subset.rfl
    (fun x => cokGramOp (M x) (L x)) (fun x => (cokGramOp (M x) (L x)).inverse) hOpSm
    (fun x hx => (cokGramOp_inv_entry hc (hLow x hx)).1.self_comp_inverse)
    (fun x hx => (cokGramOp_inv_entry hc (hLow x hx)).1.inverse_comp_self)
    w K (M_R := c_cok⁻¹) (M_T := c_cok⁻¹ * M_op) (inv_pos.mpr hc) (by dsimp only [M_op, M_gram]; positivity)
    (fun x hx => (cokGramOp_inv_entry hc (hLow x hx)).2.1)
    (fun j _ hjK x hx => (hOpJet.2.2 j hjK x hx).trans_eq (by field_simp [hc.ne']))
  have hInvEntry (r k : Fin n) :
      JetBudget K w Ω Ω (fun x => (carrierCokernelGram (M x) (L x))⁻¹ r k) M_inv := by
    let readRK : (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) r : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace.single k (1 : ℂ)))
    have hReadNorm : ‖readRK‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]
      exact (PiLp.norm_apply_le _ r).trans ((T.le_opNorm _).trans (by simp [EuclideanSpace.single, PiLp.norm_single]))
    have hJ : JetBudget K w Ω Ω (fun x => (cokGramOp (M x) (L x)).inverse) M_inv :=
      ⟨hInvSm.of_le (by simp), hInvWJB⟩
    have h1 := jetBudget_increase (jetBudget_clm opΩ Subset.rfl readRK hJ)
      ((mul_le_mul_of_nonneg_right hReadNorm hInvWJB.1).trans_eq (one_mul _))
    exact jetBudget_congr opΩ Subset.rfl h1 fun x hx =>
      ((cokGramOp_inv_entry hc (hLow x hx)).2.2 r k).symm
  have hProd := jetBudget_sum opΩ Subset.rfl Finset.univ
    (fun r x => star (M x r a) * (carrierCokernelGram (M x) (L x))⁻¹ r l)
    (fun _ => (2 : ℝ) ^ K * M_M * M_inv)
    fun r _ => JetBudget.bilinear opΩ Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hConj (hMjet r a)) (hInvEntry r l)
  refine jetBudget_congr opΩ Subset.rfl (jetBudget_increase hProd (le_of_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_R]))) fun x _ => ?_
  simp [canonicalCarrierRightInverse, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Helper: positive-order (`1 ≤ j ≤ K`) bilinear `gap`-scaled jet bound (`M_df * gap` + `M_dg * gap` ⇒ `C * gap`). -/
private lemma posDeriv_bilinear_gap {E_dom V₁ V₂ W : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : ℕ} {Ω : Set E_dom} (opΩ : IsOpen Ω)
    (B : V₁ →L[ℝ] V₂ →L[ℝ] W) (hB : ‖B‖ ≤ 1)
    {f : E_dom → V₁} {g : E_dom → V₂} {M₁ M₂ D₁ D₂ gap : ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hD1 : 0 ≤ D₁) (hD2 : 0 ≤ D₂) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hf : JetBudget K ⟨1, one_pos⟩ Ω Ω f M₁) (hg : JetBudget K ⟨1, one_pos⟩ Ω Ω g M₂)
    (hfd : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j f x‖ ≤ D₁ * gap)
    (hgd : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j g x‖ ≤ D₂ * gap) :
    ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤
        ((2 : ℝ) ^ K * (D₁ * M₂ + M₁ * D₂ + D₁ * D₂)) * gap := by
  intro j hj1 hjK x hx
  have hLeib := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hf.1.of_le (by exact_mod_cast hjK)) (hg.1.of_le (by exact_mod_cast hjK))
    opΩ.uniqueDiffOn hx le_rfl hB
  simp_rw [iteratedFDerivWithin_of_isOpen _ opΩ hx] at hLeib
  refine hLeib.trans ?_
  have hTerm (r : ℕ) (hr : r ∈ Finset.range (j + 1)) :
      (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r f x‖ * ‖iteratedFDeriv ℝ (j - r) g x‖ ≤
        (j.choose r : ℝ) * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) := by
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · have hf0 : ‖iteratedFDeriv ℝ 0 f x‖ ≤ M₁ := by simpa only [pow_zero, one_mul] using hf.2.2 0 (Nat.zero_le _) x hx
      have hgj : ‖iteratedFDeriv ℝ (j - 0) g x‖ ≤ D₂ * gap := by simpa only [Nat.sub_zero] using hgd j hj1 hjK x hx
      exact (mul_le_mul hf0 hgj (norm_nonneg _) hM1).trans (by nlinarith [mul_nonneg hD1 hM2, mul_nonneg hD1 hD2, hgap])
    · rcases Nat.eq_zero_or_pos (j - r) with h0 | h1
      · have hg0 : ‖iteratedFDeriv ℝ (j - r) g x‖ ≤ M₂ := by
          rw [h0]; simpa only [pow_zero, one_mul] using hg.2.2 0 (Nat.zero_le _) x hx
        have hfr : ‖iteratedFDeriv ℝ r f x‖ ≤ D₁ * gap := hfd r hr1 (hrj.trans hjK) x hx
        exact (mul_le_mul hfr hg0 (norm_nonneg _) (by positivity)).trans
          (by nlinarith [mul_nonneg hM1 hD2, mul_nonneg hD1 hD2, hgap])
      · have hfr : ‖iteratedFDeriv ℝ r f x‖ ≤ D₁ * gap := hfd r hr1 (hrj.trans hjK) x hx
        have hgj : ‖iteratedFDeriv ℝ (j - r) g x‖ ≤ D₂ * gap := hgd (j - r) h1 (by omega) x hx
        have hgg : gap * gap ≤ gap := mul_le_of_le_one_right hgap.le hgap1
        calc
          ‖iteratedFDeriv ℝ r f x‖ * ‖iteratedFDeriv ℝ (j - r) g x‖
              ≤ (D₁ * gap) * (D₂ * gap) := mul_le_mul hfr hgj (norm_nonneg _) (by positivity)
          _ = (D₁ * D₂) * (gap * gap) := by ring
          _ ≤ (D₁ * D₂) * gap := mul_le_mul_of_nonneg_left hgg (mul_nonneg hD1 hD2)
          _ ≤ (D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap := by nlinarith [mul_nonneg hD1 hM2, mul_nonneg hM1 hD2, hgap]
  have hSum : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r f x‖ * ‖iteratedFDeriv ℝ (j - r) g x‖ ≤
      (2 : ℝ) ^ j * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) :=
            Finset.sum_le_sum hTerm
      _ = (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ)) * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) :=
            (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ j * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have hPow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hjK
  calc
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r f x‖ * ‖iteratedFDeriv ℝ (j - r) g x‖
        ≤ (2 : ℝ) ^ j * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) := hSum
    _ ≤ (2 : ℝ) ^ K * ((D₁ * M₂ + M₁ * D₂ + D₁ * D₂) * gap) :=
          mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = ((2 : ℝ) ^ K * (D₁ * M₂ + M₁ * D₂ + D₁ * D₂)) * gap := by ring

private lemma slowSpatial_unit_eval {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O_big : Set (E n)} (opObig : IsOpen O_big)
    {Ω_u : Set (E n × Ang)} (opΩu : IsOpen Ω_u)
    {c₀ : E n} {b w_big : Pos} (hbw : (b : ℝ) ≤ (w_big : ℝ))
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
    {Q_quad : ℕ} {C_ratio gap : ℝ} (hCrat : 0 ≤ C_ratio) (hgap : 0 < gap)
    (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    {f : E n → V} {M_f : ℝ} (hf : ForcingJet Q_quad w_big O_big O_big f M_f) :
    JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => f (c₀ + (b : ℝ) • q.1)) M_f ∧
    ∀ r, 1 ≤ r → r ≤ Q_quad → ∀ q ∈ Ω_u,
      ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => f (c₀ + (b : ℝ) • q'.1)) q‖ ≤ (M_f * C_ratio) * gap := by
  have hJb : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => f (c₀ + (b : ℝ) • q.1)) M_f := by
    have h1 := spatial_forcingJet_unit_eval opObig opΩu hMaps (kOrd := 0)
      (by
        have hc' := hf.change_width (v := b) (U' := O_big) (Z' := O_big) le_rfl Subset.rfl Subset.rfl
        simpa only [zero_add, max_eq_left ((div_le_one w_big.property).mpr hbw), one_pow, one_mul] using hc') Fin.elim0
    refine jetBudget_congr opΩu Subset.rfl h1 fun q _ => ?_
    simp [iteratedFDeriv_zero_apply]
  refine ⟨hJb, fun r hr1 hrQ q hq => ?_⟩
  let L_b : E n × Ang →L[ℝ] E n := (b : ℝ) • ContinuousLinearMap.fst ℝ (E n) Ang
  have hLbNorm : ‖L_b‖ ≤ (b : ℝ) := ContinuousLinearMap.opNorm_le_bound _ b.property.le fun v => by
    change ‖(b : ℝ) • v.1‖ ≤ (b : ℝ) * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg b.property.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) b.property.le
  have hAt : ContDiffAt ℝ ∞ f (c₀ + (b : ℝ) • q.1) := hf.smooth.contDiffAt (opObig.mem_nhds (hMaps hq))
  have hShiftAt : ContDiffAt ℝ ∞ (fun x : E n => f (c₀ + x)) (L_b q) :=
    hAt.comp (L_b q) (contDiff_const.add contDiff_id).contDiffAt
  have hEq : (fun q' : E n × Ang => f (c₀ + (b : ℝ) • q'.1)) = (fun x : E n => f (c₀ + x)) ∘ L_b := rfl
  rw [hEq, iteratedFDeriv_comp_clm_right_at L_b (k := r) hShiftAt,
    iteratedFDeriv_comp_add_left]
  have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ r f (c₀ + L_b q)) (fun _ : Fin r => L_b)
  have hP : (∏ _l : Fin r, ‖L_b‖) ≤ (b : ℝ) ^ r := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLbNorm r
  have hBd := hf.budget.2.2 r hrQ (c₀ + L_b q) (hMaps hq)
  have hPowR : ((b : ℝ) / (w_big : ℝ)) ^ r ≤ C_ratio * gap :=
    ((pow_le_pow_of_le_one (div_nonneg b.property.le w_big.property.le) ((div_le_one w_big.property).mpr hbw) hr1).trans_eq (pow_one _)).trans hRatioGap
  have hMf0 : 0 ≤ M_f := hf.budget.2.1
  calc
    ‖(iteratedFDeriv ℝ r f (c₀ + L_b q)).compContinuousLinearMap (fun _ => L_b)‖
        ≤ ‖iteratedFDeriv ℝ r f (c₀ + L_b q)‖ * (b : ℝ) ^ r := hOp.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
    _ = ((b : ℝ) / (w_big : ℝ)) ^ r * ((w_big : ℝ) ^ r * ‖iteratedFDeriv ℝ r f (c₀ + L_b q)‖) := by
          rw [div_pow]; field_simp [(pow_pos w_big.property r).ne']
    _ ≤ (C_ratio * gap) * M_f := mul_le_mul hPowR hBd (mul_nonneg (pow_nonneg w_big.property.le r) (norm_nonneg _)) (mul_nonneg hCrat hgap.le)
    _ = (M_f * C_ratio) * gap := by ring

/-- **Complete Room Grade-Matched History Jets (`exists_room_history_gradeMatched_jets`)**:
Combines `exists_room_whitenedOperator_cut_jet_bound`, `exists_canonicalCarrierRightInverse_jet_bound`,
and `exists_normalizedCoefficients_gradeMatched_jet_bound` to deliver BOTH `GradedCoefficients` AND
grade-matched unit-space `JetBudget Q_quad ⟨1, one_pos⟩` of `fs` (`≤ C_hist * (1 + gap⁻¹)^(S_ord - t.val)`),
feeding directly into `Neon2MainRoomHomotopy.room_monomial_homotopy_from_taylorCoeff` and
`exists_room_sourceProjection_price`! -/
theorem exists_room_history_gradeMatched_jets {k : ℕ} {M S Ang : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord Q_quad : ℕ)
    (M_H c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ c_cok c_U : ℝ)
    (hc : 0 < c_pd) (hLhx : 1 ≤ L_hx) (hLslow : 0 ≤ L_slow) (hMP : 0 ≤ M_P) (hMdP : 0 ≤ M_dP)
    (hMincl : 0 ≤ M_incl) (hCrat : 0 ≤ C_ratio) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hcCok : 0 < c_cok) (hcU : 0 < c_U) :
    ∃ C_hist : ℝ, 1 ≤ C_hist ∧
      ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
        (hμ : 0 < μ) (hμ1 : μ ≤ 1)
        («D» : NormalMeanChart S k F e μ) (hDj : «D».stress = j)
        (met : S ≃L[ℝ] StrongDual ℝ S)
        (O_big : Set (E n)) (opObig : IsOpen O_big) (hObigSub : O_big ⊆ «D».domain)
        (hMetEq : ∀ x ∈ O_big, «D».metric x = met)
        (x₀ : E n) (hx₀ : x₀ ∈ O_big)
        (hSmall : ∀ z ∈ O_big,
          ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
        (basis : Module.Basis (Fin n) ℝ («D».row x₀).ker)
        (hBasNorm : ∀ a : Fin n, ‖(basis a : S)‖ = 1)
        (hCoordNorm : ∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1)
        (b w_big : Pos) (hb1 : (b : ℝ) ≤ 1) (hbw : (b : ℝ) ≤ (w_big : ℝ))
        (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1) (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
        (R₀ R_B F₀ E₁ : ℝ),
        let «G» := F ∘ (e.symm : E n → M)
        let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀ hObigSub hSmall
        PhysicalSourceRowGeometry j μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
          O_big O_big b b (S_ord + 2 + Q_quad) cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
        ForcingJet (S_ord + 2 + Q_quad) w_big O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
        ForcingJet (S_ord + 2 + Q_quad) w_big O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
        ForcingJet Q_quad w_big O_big O_big graph.inclusion M_incl →
        ∀ (c₀ : E n) (Ω_u : Set (E n × Ang)) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → S),
        (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
          (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
        (∀ q ∈ Ω_u,
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
        ContDiffOn ℝ ∞ (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
        (∀ r, 1 ≤ r → r ≤ Q_quad → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r (fun q' : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
        (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
          ∀ r, 1 ≤ r → r ≤ Q_quad → ∀ q ∈ Ω_u,
            ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
        (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
          ∀ r, 1 ≤ r → r ≤ Q_quad → ∀ q ∈ Ω_u,
            ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
        ‖graph.coordinates‖ ≤ M_P →
        let rows := fun p : E n × Ang => nativeGraphRows «D» graph basis p.1
        let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
        let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress «G» (rows p)
        let dir := fun (p : E n × Ang) i => physicalKernelSymbol «D».stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))
        let L : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft «D» graph basis (lLeft p) r a : ℂ)
        let B := fun p : E n × Ang => nativeRightColumn (bRight p)
        let U := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
        let R := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
        let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
        (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
          c_cok * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
            carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
              (L (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, (twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
          ∀ v : EuclideanSpace ℂ (Fin 2),
            c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2)))|) →
        let fs := materialCoefficients Qop R L B 1 U (fun _ => (b : ℂ)) S_ord
        (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ i : Fin n,
          ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) i).totalDegree ≤ 3 * S_ord) ∧
        ∀ t : Fin (S_ord + 1), ∀ i : Fin n,
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang => polyCutVec (3 * S_ord)
              ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) i))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)) := by
  classical
  obtain ⟨M_Q, hMQ0, hQspec⟩ := exists_room_whitenedOperator_cut_jet_bound (k := k) (M := M) (Ang := Ang)
    j S_ord Q_quad M_H c_pd M_ξ L_hx M_P M_dP M_incl cG G₀ H₀ hc hLhx hMP hMdP hMincl hcG hG₀ hH₀
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j.toLinearMap)
  let K2 : ℝ := (2 : ℝ) ^ Q_quad
  let M_car0 : ℝ := K2 * (C_mix * L_hx) * (K2 * M_P * M_incl)
  let M_L : ℝ := M_P * L_hx
  let M_B : ℝ := 2 * L_hx
  obtain ⟨M_R, hMR0, hRspec⟩ := exists_canonicalCarrierRightInverse_jet_bound (E_dom := E n × Ang) n Q_quad
    M_car0 M_L c_cok (by positivity) (by positivity) hcCok
  -- Pullback bounds on `nativeRoot` AND `fderiv (nativeRoot)` on `compactHessXi n M_H c_pd M_ξ`
  let P_hx := HessVec n × StrongDual ℝ (E n)
  let W_hx : Set P_hx := omegaHess n ×ˢ Set.univ
  let K_hx : Set P_hx := compactHessXi n M_H c_pd M_ξ
  have hWhxOpen : IsOpen W_hx := (isOpen_omegaHess n).prod isOpen_univ
  have hKhxComp : IsCompact K_hx := isCompact_compactHessXi n M_H c_pd M_ξ
  have hKhxSub : K_hx ⊆ W_hx := compactHessXi_subset_omegaHess n hc
  let H_sym (p : P_hx) : Matrix (Fin n) (Fin n) ℂ := hessVecToSymMatrix p.1
  have hHsymSm (r c : Fin n) : ContDiffOn ℝ ∞ (fun p : P_hx => H_sym p r c) W_hx := by
    have h1 : ContDiff ℝ ∞ (fun p : P_hx => p.1 (r, c)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : P_hx => p.1 (c, r)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (c, r) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    exact ((h1.add h2).div_const 2).contDiffOn
  have hRootSm := (nativeRoot_material_entries H_sym W_hx hHsymSm
    (fun p _ => hessVecToSymMatrix_transpose p.1) (fun p hp => hp.1)).1
  choose M_rt hMrt0 hMrtSpec using fun rc : Fin n × Fin n =>
    exists_compact_pullback_jetBudget (E_dom := E n × Ang) Q_quad hWhxOpen hKhxComp hKhxSub
      (fun p : P_hx => nativeRoot (H_sym p) rc.1 rc.2) (hRootSm rc.1 rc.2) L_hx hLhx
  choose M_drt hMdrt0 hMdrtSpec using fun rc : Fin n × Fin n =>
    exists_compact_pullback_jetBudget (E_dom := E n × Ang) Q_quad hWhxOpen hKhxComp hKhxSub
      (fderiv ℝ (fun p : P_hx => nativeRoot (H_sym p) rc.1 rc.2)) ((hRootSm rc.1 rc.2).fderiv_of_isOpen hWhxOpen (m := ∞) (by simp)) L_hx hLhx
  obtain ⟨M_rtMax, hMrtMax⟩ := (Set.finite_range M_rt).bddAbove
  obtain ⟨M_drtMax, hMdrtMax⟩ := (Set.finite_range M_drt).bddAbove
  let B_rt : ℝ := max 1 M_rtMax
  let B_drt : ℝ := max 1 M_drtMax
  have hBrt1 : 1 ≤ B_rt := le_max_left _ _
  have hBdrt1 : 1 ≤ B_drt := le_max_left _ _
  -- Pure Stage-A constants `M_U` and `M_dU` for `U = realMatrixC (nativeRoot H) * (L * symbolColumns dir B)ᵀ`
  let M_dir0 : ℝ := K2 * (C_mix * M_P) * M_incl
  let D_dir0 : ℝ := K2 * ((C_mix * M_P * C_ratio) * M_incl + (C_mix * M_P) * (M_incl * C_ratio) +
    (C_mix * M_P * C_ratio) * (M_incl * C_ratio))
  let D_B : ℝ := 2 * L_slow
  let D_L : ℝ := M_P * L_slow
  let D_rt : ℝ := K2 * B_drt * L_slow
  let M_DB : ℝ := (n : ℝ) * (K2 * M_dir0 * M_B)
  let D_DB : ℝ := (n : ℝ) * (K2 * (D_dir0 * M_B + M_dir0 * D_B + D_dir0 * D_B))
  let M_LDB : ℝ := (n : ℝ) * (K2 * M_L * M_DB)
  let D_LDB : ℝ := (n : ℝ) * (K2 * (D_L * M_DB + M_L * D_DB + D_L * D_DB))
  let M_U1 : ℝ := (n : ℝ) * (K2 * B_rt * M_LDB)
  let D_U1 : ℝ := (n : ℝ) * (K2 * (D_rt * M_LDB + B_rt * D_LDB + D_rt * D_LDB))
  let M_U : ℝ := (2 * (n : ℝ)) * M_U1
  let M_dU : ℝ := (2 * (n : ℝ)) * D_U1
  obtain ⟨C_hist, hChist1, hGradSpec⟩ := exists_normalizedCoefficients_gradeMatched_jet_bound (E_dom := E n × Ang)
    n (Fin n) S_ord Q_quad M_Q M_R M_L M_B M_U M_dU c_U
    hMQ0 hMR0 (by positivity) (by positivity) (by positivity) (by positivity) hcU
  refine ⟨C_hist, hChist1, ?_⟩
  intro F e μ hμ hμ1 «D» hDj met O_big opObig hObigSub hMetEq x₀ hx₀ hSmall basis hBasNorm hCoordNorm
    b w_big hb1 hbw gap hgap hgap1 hRatioGap R₀ R_B F₀ E₁ «G» graph hGeo hHess hPFJw hDFJw hInclw
    c₀ Ω_u opΩu hMaps H ξ bRight lLeft hHsym hHXMem hHXSm hHXJet hHXSlow hBrSpec hLlSpec hCoordOp
    rows car con dir L B U R Qop hCokLow hULow hResGap fs
  have hPFJb : ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P := by
    have h1 := hPFJw.change_width (v := b) (U' := O_big) (Z' := O_big) le_rfl Subset.rfl Subset.rfl
    simpa only [max_eq_left ((div_le_one w_big.property).mpr hbw), one_pow, one_mul] using h1
  have hDFJb : ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP := by
    have h1 := hDFJw.change_width (v := b) (U' := O_big) (Z' := O_big) le_rfl Subset.rfl Subset.rfl
    simpa only [max_eq_left ((div_le_one w_big.property).mpr hbw), one_pow, one_mul] using h1
  have hInclb : ForcingJet Q_quad b O_big O_big graph.inclusion M_incl := by
    have h1 := hInclw.change_width (v := b) (U' := O_big) (Z' := O_big) le_rfl Subset.rfl Subset.rfl
    simpa only [max_eq_left ((div_le_one w_big.property).mpr hbw), one_pow, one_mul] using h1
  obtain ⟨Q_cut, hQcutSpec⟩ := hQspec hμ hμ1 «D» hDj met O_big opObig hObigSub hMetEq x₀ hx₀ hSmall basis hBasNorm
    b hb1 R₀ R_B F₀ E₁ hGeo hHess hPFJb hDFJb hInclb c₀ Ω_u opΩu hMaps H ξ hHsym hHXMem hHXSm hHXJet
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let P_ker : E n → (S →L[ℝ] S) := fun y => metricKernelProjection met («D».row y)
  have hKerEq (y : E n) (hy : y ∈ O_big) (v : S) : «D».kernelPart y v = P_ker y v := by
    simp only [P_ker, NormalMeanChart.kernelPart, hMetEq y hy]; rfl
  -- `L`, `B`, `car`, `dir`, `nativeRoot`, `R`, and `U` `JetBudget`s + `gap`-scaled positive derivatives!
  have hLjet (r : Fin 2) (a : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => L (c₀ + (b : ℝ) • q.1, q.2) r a) M_L ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => L (c₀ + (b : ℝ) • q'.1, q'.2) r a) q‖ ≤ D_L * gap := by
    let evL : S →L[ℝ] ℂ := Complex.ofRealCLM.comp ((basis.coord a).toContinuousLinearMap.comp graph.coordinates)
    have hEvNorm : ‖evL‖ ≤ M_P := by
      calc
        ‖evL‖ ≤ ‖Complex.ofRealCLM‖ * (‖(basis.coord a).toContinuousLinearMap‖ * ‖graph.coordinates‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (1 * M_P) := mul_le_mul
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Complex.norm_real])
            (mul_le_mul (hCoordNorm a) hCoordOp (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = M_P := by ring
    refine ⟨jetBudget_increase (jetBudget_clm opΩu Subset.rfl evL (hLlSpec r).2.1) (mul_le_mul_of_nonneg_right hEvNorm (zero_le_one.trans hLhx)),
      fun d' hd1 hdQ q hq => ?_⟩
    have hC := evL.norm_iteratedFDeriv_comp_left (((hLlSpec r).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by simp)) (n := d') le_rfl
    exact hC.trans (mul_le_mul hEvNorm ((hLlSpec r).2.2 d' hd1 hdQ q hq) (norm_nonneg _) hMP |>.trans_eq (by dsimp only [D_L]; ring))
  have hBjet (l : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => B (c₀ + (b : ℝ) • q.1, q.2) l) M_B ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => B (c₀ + (b : ℝ) • q'.1, q'.2) l) q‖ ≤ D_B * gap := by
    let ev0 : StrongDual ℝ (E n) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (e₀ l))
    let ev1 : StrongDual ℝ (E n) →L[ℝ] ℂ := Complex.I • ev0
    have hEv0 : ‖ev0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => by
      rw [one_mul]; change ‖(α (e₀ l) : ℂ)‖ ≤ ‖α‖; rw [Complex.norm_real]; exact (α.le_opNorm _).trans (by simp [e₀])
    have hEv1 : ‖ev1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => by
      rw [one_mul]; change ‖Complex.I * (α (e₀ l) : ℂ)‖ ≤ ‖α‖; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (α.le_opNorm _).trans (by simp [e₀])
    have h0 := jetBudget_increase (jetBudget_clm opΩu Subset.rfl ev0 (hBrSpec 0).2.1)
      ((mul_le_mul_of_nonneg_right hEv0 (zero_le_one.trans hLhx)).trans_eq (one_mul _))
    have h1 := jetBudget_increase (jetBudget_clm opΩu Subset.rfl ev1 (hBrSpec 1).2.1)
      ((mul_le_mul_of_nonneg_right hEv1 (zero_le_one.trans hLhx)).trans_eq (one_mul _))
    have hEq : (fun q : E n × Ang => B (c₀ + (b : ℝ) • q.1, q.2) l) = fun q : E n × Ang => ev0 (bRight (c₀ + (b : ℝ) • q.1, q.2) 0) +
        ev1 (bRight (c₀ + (b : ℝ) • q.1, q.2) 1) := by
      funext q; simp [B, nativeRightColumn, ev0, ev1, e₀, mul_comm Complex.I]
    refine ⟨jetBudget_congr opΩu Subset.rfl (jetBudget_increase (jetBudget_add opΩu Subset.rfl h0 h1)
      (le_of_eq (by dsimp only [M_B]; ring))) fun q _ => (congrFun hEq q).symm, fun d' hd1 hdQ q hq => ?_⟩
    rw [hEq]
    change ‖iteratedFDeriv ℝ d' ((⇑ev0 ∘ fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) 0) +
        (⇑ev1 ∘ fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) 1)) q‖ ≤ _
    rw [iteratedFDeriv_add_apply ((ev0.contDiff.comp_contDiffOn (hBrSpec 0).1).contDiffAt (opΩu.mem_nhds hq) |>.of_le (by simp))
      ((ev1.contDiff.comp_contDiffOn (hBrSpec 1).1).contDiffAt (opΩu.mem_nhds hq) |>.of_le (by simp))]
    have hA0 := (ev0.norm_iteratedFDeriv_comp_left (((hBrSpec 0).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by simp)) le_rfl).trans
      ((mul_le_mul hEv0 ((hBrSpec 0).2.2 d' hd1 hdQ q hq) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hA1 := (ev1.norm_iteratedFDeriv_comp_left (((hBrSpec 1).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by simp)) le_rfl).trans
      ((mul_le_mul hEv1 ((hBrSpec 1).2.2 d' hd1 hdQ q hq) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (norm_add_le _ _).trans ((add_le_add hA0 hA1).trans_eq (by dsimp only [D_B]; ring))
  -- Spatial `P_ker` and `graph.inclusion` slow jets
  have hPFJ := hPFJw.change_width (k := Q_quad) (v := w_big) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
  have hPkerSlow := slowSpatial_unit_eval opObig opΩu hbw hMaps hCrat hgap hRatioGap
    (by simpa only [div_self w_big.property.ne', max_self, one_pow, one_mul] using hPFJ)
  have hInclSlow := slowSpatial_unit_eval opObig opΩu hbw hMaps hCrat hgap hRatioGap hInclw
  have hInclA (a : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a)) M_incl ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => graph.inclusion (c₀ + (b : ℝ) • q'.1) (basis a)) q‖ ≤ (M_incl * C_ratio) * gap := by
    letI : NormedAddCommGroup ((«D».row x₀).ker →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((«D».row x₀).ker →L[ℝ] S) := ContinuousLinearMap.toNormedSpace
    let evA : ((«D».row x₀).ker →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (basis a)
    have hEvA : ‖evA‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]; exact (T.le_opNorm (basis a)).trans (by change ‖T‖ * ‖(basis a : S)‖ ≤ ‖T‖; rw [hBasNorm a, mul_one])
    refine ⟨jetBudget_increase (jetBudget_clm opΩu Subset.rfl evA hInclSlow.1) ((mul_le_mul_of_nonneg_right hEvA hMincl).trans_eq (one_mul _)),
      fun d' hd1 hdQ q hq =>
        (evA.norm_iteratedFDeriv_comp_left ((hInclSlow.1.1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)) le_rfl).trans
          ((mul_le_mul hEvA (hInclSlow.2 d' hd1 hdQ q hq) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩
  -- `dir` at `c₀ + b • q.1` has `JetBudget` `M_dir0` and positive derivatives `≤ D_dir0 * gap`
  have hDirSlow (r a i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a i) M_dir0 ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a i) q‖ ≤ D_dir0 * gap := by
    let L_r : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ S S ℂ
        (Complex.ofRealCLM.comp (mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ r))
          (InnerProductSpace.toDual ℝ (E n) (e₀ i))))
    have hLrNorm : ‖L_r‖ ≤ C_mix := ContinuousLinearMap.opNorm_le_bound _ hCmix0 fun K => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ r))
        (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (K v) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, hDj]
      have h1 := room_mixedStressCovector_norm_le j (InnerProductSpace.toDual ℝ (E n) (e₀ r))
        (InnerProductSpace.toDual ℝ (E n) (e₀ i))
      have h2 (t : Fin n) : ‖InnerProductSpace.toDual ℝ (E n) (e₀ t)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; simp [e₀]
      rw [h2 r, h2 i, mul_one, mul_one] at h1
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 (K.le_opNorm v) (norm_nonneg _) hCmix0)).trans_eq (by ring)
    have hLP := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_r hPkerSlow.1) (mul_le_mul_of_nonneg_right hLrNorm hMP)
    have hLPd (d' : ℕ) (hd1 : 1 ≤ d') (hdQ : d' ≤ Q_quad) (q : E n × Ang) (hq : q ∈ Ω_u) :
        ‖iteratedFDeriv ℝ d' (fun q' => L_r (P_ker (c₀ + (b : ℝ) • q'.1))) q‖ ≤ (C_mix * M_P * C_ratio) * gap :=
      (L_r.norm_iteratedFDeriv_comp_left ((hPkerSlow.1.1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)) le_rfl).trans
        ((mul_le_mul hLrNorm (hPkerSlow.2 d' hd1 hdQ q hq) (norm_nonneg _) hCmix0).trans_eq (by ring))
    have hEq : EqOn (fun q => (L_r (P_ker (c₀ + (b : ℝ) • q.1))) (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a)))
        (fun q => dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a i) Ω_u := fun q hq => by
      change ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ r))
        (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P_ker (c₀ + (b : ℝ) • q.1) (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ) = _
      rw [← hKerEq _ (hMaps hq)]; rfl
    have hBil := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] ℂ))
      ContinuousLinearMap.norm_id_le hLP (hInclA a).1
    refine ⟨jetBudget_congr opΩu Subset.rfl hBil hEq, fun d' hd1 hdQ q hq => ?_⟩
    have hGerm : (fun q' => dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a i) =ᶠ[𝓝 q]
        (fun q' => (L_r (P_ker (c₀ + (b : ℝ) • q'.1))) (graph.inclusion (c₀ + (b : ℝ) • q'.1) (basis a))) :=
      Filter.eventually_of_mem (opΩu.mem_nhds hq) fun q' hq' => (hEq hq').symm
    rw [(hGerm.iteratedFDeriv ℝ d').eq_of_nhds]
    exact posDeriv_bilinear_gap opΩu (ContinuousLinearMap.id ℝ (S →L[ℝ] ℂ)) ContinuousLinearMap.norm_id_le
      (by positivity) hMincl (by positivity) (by positivity) hgap hgap1 hLP (hInclA a).1 hLPd (hInclA a).2 d' hd1 hdQ q hq
  -- `Complex.I • car` `JetBudget M_car0` → `R` `JetBudget M_R` via `exists_canonicalCarrierRightInverse_jet_bound`!
  have hCarJet (a i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q => (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1)) a i) M_car0 := by
    let L_m : P_hx →L[ℝ] StrongDual ℝ S :=
      ((ContinuousLinearMap.compL ℝ S (E n) ℝ).flip
        (contractionKernelCovectorOperator «D».stress.toLinearMap (InnerProductSpace.toDual ℝ (E n) (e₀ i)))).comp
        (ContinuousLinearMap.snd ℝ (HessVec n) (StrongDual ℝ (E n)))
    have hLmNorm : ‖L_m‖ ≤ C_mix := ContinuousLinearMap.opNorm_le_bound _ hCmix0 fun p => by
      change ‖mixedStressCovector «D».stress p.2 (InnerProductSpace.toDual ℝ (E n) (e₀ i))‖ ≤ C_mix * ‖p‖
      rw [hDj]
      have h1 := room_mixedStressCovector_norm_le j p.2 (InnerProductSpace.toDual ℝ (E n) (e₀ i))
      have h2 : ‖InnerProductSpace.toDual ℝ (E n) (e₀ i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simp [e₀]
      rw [h2, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_snd_le p) hCmix0)
    have hM1 := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_m hHXJet)
      (mul_le_mul_of_nonneg_right hLmNorm (zero_le_one.trans hLhx))
    have hVec := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] S))
      ContinuousLinearMap.norm_id_le hPkerSlow.1 (hInclA a).1
    have hReal := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
      ContinuousLinearMap.norm_id_le hM1 hVec
    let L_ic : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    have hLic : ‖L_ic‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [L_ic]
    have hC := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_ic hReal)
      ((mul_le_mul_of_nonneg_right hLic (by positivity)).trans_eq (one_mul _))
    refine jetBudget_congr opΩu Subset.rfl hC fun q hq => ?_
    change Complex.I * ((mixedStressCovector «D».stress (ξ (c₀ + (b : ℝ) • q.1, q.2))
      (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (P_ker (c₀ + (b : ℝ) • q.1) (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ) = _
    rw [← hKerEq _ (hMaps hq)]; rfl
  have hCarSm (a i : Fin n) : ContDiffOn ℝ ∞
      (fun q : E n × Ang => (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1)) a i) Ω_u := by
    have h1 := (nativeGraphSymbol_joint «D» graph basis Ω_u (fun q => c₀ + (b : ℝ) • q.1)
      (fun q => ξ (c₀ + (b : ℝ) • q.1, q.2))
      (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn hMaps
      (contDiff_snd.comp_contDiffOn hHXSm) a i).comp
      (contDiffOn_id.prodMk (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn)
      (fun q hq => ⟨hq, hObigSub (hMaps hq)⟩)
    exact contDiffOn_const.mul h1
  have hLsm (r : Fin 2) (a : Fin n) : ContDiffOn ℝ ∞ (fun q : E n × Ang => L (c₀ + (b : ℝ) • q.1, q.2) r a) Ω_u :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((basis.coord a).toContinuousLinearMap.comp graph.coordinates).contDiff.comp_contDiffOn (hLlSpec r).1)
  have hRjet := hRspec opΩu ⟨1, one_pos⟩
    (fun q => Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
    (fun q => L (c₀ + (b : ℝ) • q.1, q.2)) hCarSm hLsm hCarJet (fun r a => (hLjet r a).1) hCokLow
  -- `nativeRoot (H q)` `JetBudget` `B_rt` + positive derivatives `≤ D_rt * gap` (via `fderiv` pullback trick!)
  let hxRaw : E n × Ang → P_hx := fun q =>
    (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
     ξ (c₀ + (b : ℝ) • q.1, q.2))
  have hRawW : MapsTo hxRaw Ω_u W_hx := fun q hq => by
    refine ⟨?_, mem_univ _⟩
    change (phaseImaginaryWeight (hessVecToSymMatrix (hxRaw q).1)).PosDef
    rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]; exact (hHsym q hq).2
  have hRtSlow (r c : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => (nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r c : ℂ)) B_rt ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => (nativeRoot (H (c₀ + (b : ℝ) • q'.1, q'.2)) r c : ℂ)) q‖ ≤ D_rt * gap := by
    have h0 := hMrtSpec (r, c) ⟨1, one_pos⟩ opΩu Subset.rfl hxRaw hHXSm hRawW hHXMem hHXJet
    have hReal : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r c) B_rt :=
      jetBudget_congr opΩu Subset.rfl
        (jetBudget_increase h0 ((hMrtMax ⟨(r, c), rfl⟩).trans (le_max_right 1 _))) fun q hq => by
          change nativeRoot (H_sym (hxRaw q)) r c = nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r c
          dsimp only [H_sym, hxRaw]; rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]
    have hOfRNorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Complex.norm_real]
    have hC := jetBudget_increase (jetBudget_clm opΩu Subset.rfl Complex.ofRealCLM hReal)
      ((mul_le_mul_of_nonneg_right hOfRNorm hReal.2.1).trans_eq (one_mul _))
    refine ⟨hC, fun d' hd1 hdQ q hq => ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd1)
    have hFdRt := jetBudget_increase (hMdrtSpec (r, c) ⟨1, one_pos⟩ opΩu Subset.rfl hxRaw hHXSm hRawW hHXMem hHXJet)
      ((hMdrtMax ⟨(r, c), rfl⟩).trans (le_max_right 1 _))
    letI : NormedAddCommGroup (P_hx →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (P_hx →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup ((E n × Ang) →L[ℝ] P_hx) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((E n × Ang) →L[ℝ] P_hx) := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup ((E n × Ang) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((E n × Ang) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    have hFdIn : JetBudget m' ⟨1, one_pos⟩ Ω_u Ω_u (fderiv ℝ hxRaw) (L_slow * gap) := by
      refine ⟨(hHXSm.fderiv_of_isOpen opΩu (m := ∞) (by simp)).of_le (by simp), by positivity, fun k' hk' q' hq' => ?_⟩
      rw [one_pow, one_mul, norm_iteratedFDeriv_fderiv]
      exact hHXSlow (k' + 1) (Nat.succ_pos k') (by omega) q' hq'
    have hFdRt' : JetBudget m' ⟨1, one_pos⟩ Ω_u Ω_u (fun q' => fderiv ℝ (fun p : P_hx => nativeRoot (H_sym p) r c) (hxRaw q')) B_drt :=
      ⟨hFdRt.1.of_le (by exact_mod_cast (show m' ≤ Q_quad by omega)), hFdRt.2.1,
        fun k' hk' q' hq' => hFdRt.2.2 k' (by omega) q' hq'⟩
    have hComp := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.compL ℝ (E n × Ang) P_hx ℝ)
      (ContinuousLinearMap.norm_compL_le _ _ _ _) hFdRt' hFdIn
    have hGerm : fderiv ℝ (fun q' => nativeRoot (H (c₀ + (b : ℝ) • q'.1, q'.2)) r c) =ᶠ[𝓝 q]
        (fun q' => (fderiv ℝ (fun p : P_hx => nativeRoot (H_sym p) r c) (hxRaw q')).comp (fderiv ℝ hxRaw q')) := by
      filter_upwards [opΩu.mem_nhds hq] with q' hq'
      have hG1 : (fun q'' => nativeRoot (H (c₀ + (b : ℝ) • q''.1, q''.2)) r c) =ᶠ[𝓝 q']
          ((fun p : P_hx => nativeRoot (H_sym p) r c) ∘ hxRaw) :=
        Filter.eventually_of_mem (opΩu.mem_nhds hq') fun q'' hq'' => by
          change nativeRoot (H (c₀ + (b : ℝ) • q''.1, q''.2)) r c = nativeRoot (H_sym (hxRaw q'')) r c
          dsimp only [H_sym, hxRaw]; rw [hessVecToSymMatrix_of_symm _ (hHsym q'' hq'').1]
      rw [hG1.fderiv_eq]
      exact fderiv_comp q' (((hRootSm r c).contDiffAt (hWhxOpen.mem_nhds (hRawW hq'))).differentiableAt (by simp))
        ((hHXSm.contDiffAt (opΩu.mem_nhds hq')).differentiableAt (by simp))
    have hOfR := (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      ((hReal.1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)) (n := m' + 1) le_rfl).trans
      ((mul_le_mul_of_nonneg_right hOfRNorm (norm_nonneg _)).trans_eq (one_mul _))
    refine hOfR.trans ?_
    rw [← norm_iteratedFDeriv_fderiv, (hGerm.iteratedFDeriv ℝ m').eq_of_nhds]
    have hB := hComp.2.2 m' le_rfl q hq
    rw [one_pow, one_mul] at hB
    have h2 : (2 : ℝ) ^ m' ≤ K2 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact hB.trans (by
      calc
        (2 : ℝ) ^ m' * B_drt * (L_slow * gap) ≤ K2 * B_drt * (L_slow * gap) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        _ = D_rt * gap := by dsimp only [D_rt]; ring)
  -- Assemble `U = realMatrixC (nativeRoot H) * (L * symbolColumns dir B)ᵀ` slow jets → `M_U` and `M_dU * gap`!
  have hUentry (i : Fin n) (c : Fin 2) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => U (c₀ + (b : ℝ) • q.1, q.2) i c) M_U1 ∧
      ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ d' (fun q' => U (c₀ + (b : ℝ) • q'.1, q'.2) i c) q‖ ≤ D_U1 * gap := by
    have hDB (r a : Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ∑ l : Fin n,
            dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a l * B (c₀ + (b : ℝ) • q.1, q.2) l) M_DB ∧
        ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ d' (fun q' => ∑ l : Fin n,
            dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l) q‖ ≤ D_DB * gap := by
      have hTerm (l : Fin n) := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hDirSlow r a l).1 (hBjet l).1
      refine ⟨jetBudget_increase (jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun l _ => hTerm l)
        (le_of_eq (by simp [nsmul_eq_mul, M_DB, K2])), fun d' hd1 hdQ q hq => ?_⟩
      have hTermSm (l : Fin n) : ContDiffAt ℝ d'
          (fun q' : E n × Ang => dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l) q :=
        ((hTerm l).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)
      rw [iteratedFDeriv_fun_sum_apply (fun l _ => hTermSm l)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
        posDeriv_bilinear_gap opΩu (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
          (by positivity) (by positivity) (by positivity) (by positivity) hgap hgap1
          (hDirSlow r a l).1 (hBjet l).1 (hDirSlow r a l).2 (hBjet l).2 d' hd1 hdQ q hq).trans_eq (by
            simp [nsmul_eq_mul, D_DB, K2, mul_assoc]))
    have hLDB (r : Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ∑ a : Fin n,
            L (c₀ + (b : ℝ) • q.1, q.2) c a * ∑ l : Fin n,
              dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a l * B (c₀ + (b : ℝ) • q.1, q.2) l) M_LDB ∧
        ∀ d', 1 ≤ d' → d' ≤ Q_quad → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ d' (fun q' => ∑ a : Fin n,
            L (c₀ + (b : ℝ) • q'.1, q'.2) c a * ∑ l : Fin n,
              dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l) q‖ ≤ D_LDB * gap := by
      have hTerm (a : Fin n) := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hLjet c a).1 (hDB r a).1
      refine ⟨jetBudget_increase (jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun a _ => hTerm a)
        (le_of_eq (by simp [nsmul_eq_mul, M_LDB, K2])), fun d' hd1 hdQ q hq => ?_⟩
      have hTermSm (a : Fin n) : ContDiffAt ℝ d'
          (fun q' : E n × Ang => L (c₀ + (b : ℝ) • q'.1, q'.2) c a * ∑ l : Fin n,
            dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l) q :=
        ((hTerm a).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)
      rw [iteratedFDeriv_fun_sum_apply (fun a _ => hTermSm a)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
        posDeriv_bilinear_gap opΩu (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
          (by positivity) (by positivity) (by positivity) (by positivity) hgap hgap1
          (hLjet c a).1 (hDB r a).1 (hLjet c a).2 (hDB r a).2 d' hd1 hdQ q hq).trans_eq (by
            simp [nsmul_eq_mul, D_LDB, K2, mul_assoc]))
    have hTerm (r : Fin n) := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hRtSlow i r).1 (hLDB r).1
    have hEq (q : E n × Ang) : U (c₀ + (b : ℝ) • q.1, q.2) i c =
        ∑ r : Fin n, (nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) i r : ℂ) *
          ∑ a : Fin n, L (c₀ + (b : ℝ) • q.1, q.2) c a *
            ∑ l : Fin n, dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a l * B (c₀ + (b : ℝ) • q.1, q.2) l := by
      simp only [U, nativeProjectedColumn, Matrix.mul_apply, Matrix.transpose_apply, realMatrixC, symbolColumns,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    refine ⟨jetBudget_congr opΩu Subset.rfl (jetBudget_increase (jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun r _ => hTerm r)
      (le_of_eq (by simp [nsmul_eq_mul, M_U1, K2]))) fun q _ => (hEq q).symm, fun d' hd1 hdQ q hq => ?_⟩
    have hEqFn : (fun q' : E n × Ang => U (c₀ + (b : ℝ) • q'.1, q'.2) i c) =
        fun q' : E n × Ang => ∑ r : Fin n, (nativeRoot (H (c₀ + (b : ℝ) • q'.1, q'.2)) i r : ℂ) *
          ∑ a : Fin n, L (c₀ + (b : ℝ) • q'.1, q'.2) c a *
            ∑ l : Fin n, dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l :=
      funext hEq
    have hTermSm (r : Fin n) : ContDiffAt ℝ d'
        (fun q' : E n × Ang => (nativeRoot (H (c₀ + (b : ℝ) • q'.1, q'.2)) i r : ℂ) *
          ∑ a : Fin n, L (c₀ + (b : ℝ) • q'.1, q'.2) c a *
            ∑ l : Fin n, dir (c₀ + (b : ℝ) • q'.1, q'.2) r (c₀ + (b : ℝ) • q'.1) a l * B (c₀ + (b : ℝ) • q'.1, q'.2) l) q :=
      ((hTerm r).1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)
    rw [hEqFn, iteratedFDeriv_fun_sum_apply (fun r _ => hTermSm r)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ =>
      posDeriv_bilinear_gap opΩu (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
        (by positivity) (by positivity) (by positivity) (by positivity) hgap hgap1
        (hRtSlow i r).1 (hLDB r).1 (hRtSlow i r).2 (hLDB r).2 d' hd1 hdQ q hq).trans_eq (by
          simp [nsmul_eq_mul, D_U1, K2, mul_assoc]))
  -- Pack `U` into `Mat2Vec n` and invoke `exists_normalizedCoefficients_gradeMatched_jet_bound`!
  let U_vec : E n × Ang → Mat2Vec n := fun q =>
    WithLp.toLp 2 (fun ic : Fin n × Fin 2 => U (c₀ + (b : ℝ) • q.1, q.2) ic.1 ic.2)
  have hUvecSm : ContDiffOn ℝ ∞ U_vec Ω_u := by
    have hEnt (ic : Fin n × Fin 2) : ContDiffOn ℝ ∞ (fun q => U (c₀ + (b : ℝ) • q.1, q.2) ic.1 ic.2) Ω_u := by
      refine nativeProjectedColumn_smoothOn Ω_u O_big (fun q => H (c₀ + (b : ℝ) • q.1, q.2))
        (fun q => c₀ + (b : ℝ) • q.1) (fun q => dir (c₀ + (b : ℝ) • q.1, q.2))
        (fun q => L (c₀ + (b : ℝ) • q.1, q.2)) (fun q => B (c₀ + (b : ℝ) • q.1, q.2))
        (fun r c => ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
          (contDiff_fst.comp_contDiffOn hHXSm))
        (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn hMaps
        (fun q hq => (hHsym q hq).1) (fun q hq => (hHsym q hq).2)
        (fun l a r => (nativeGraphSymbol_joint «D» graph basis Ω_u (fun q => c₀ + (b : ℝ) • q.1)
          (fun _ => InnerProductSpace.toDual ℝ (E n) (e₀ l))
          (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn hMaps contDiffOn_const a r).mono
          (prod_mono Subset.rfl hObigSub))
        hLsm (fun l => nativeRightColumn_smoothOn Ω_u (fun q => bRight (c₀ + (b : ℝ) • q.1, q.2))
          (fun a => (hBrSpec a).1) l) ic.1 ic.2
    exact ((EuclideanSpace.equiv (Fin n × Fin 2) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hEnt)
  have hUvec0 (q : E n × Ang) (hq : q ∈ Ω_u) : ‖U_vec q‖ ≤ M_U := by
    have hSum : ‖U_vec q‖ ≤ ∑ ic : Fin n × Fin 2, ‖U (c₀ + (b : ℝ) • q.1, q.2) ic.1 ic.2‖ := by
      have hSq : ‖U_vec q‖ ^ 2 ≤ (∑ ic : Fin n × Fin 2, ‖U (c₀ + (b : ℝ) • q.1, q.2) ic.1 ic.2‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      nlinarith [norm_nonneg (U_vec q),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n × Fin 2))) fun ic _ =>
          norm_nonneg (U (c₀ + (b : ℝ) • q.1, q.2) ic.1 ic.2)]
    refine hSum.trans ((Finset.sum_le_sum (g := fun _ : Fin n × Fin 2 => M_U1) fun ic _ => ?_).trans_eq ?_)
    · have h0 := (hUentry ic.1 ic.2).1.2.2 0 (Nat.zero_le _) q hq
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, M_U]; ring
  have hUvecD (d' : ℕ) (hd1 : 1 ≤ d') (hdQ : d' ≤ Q_quad) (q : E n × Ang) (hq : q ∈ Ω_u) :
      (1 : ℝ) ^ d' * ‖iteratedFDeriv ℝ d' U_vec q‖ ≤ M_dU * gap := by
    rw [one_pow, one_mul]
    let inj (ic : Fin n × Fin 2) : ℂ →L[ℝ] Mat2Vec n :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single ic (1 : ℂ))).restrictScalars ℝ
    have hInjNorm (ic : Fin n × Fin 2) : ‖inj ic‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; change ‖z • EuclideanSpace.single ic (1 : ℂ)‖ ≤ ‖z‖
      rw [norm_smul, show ‖EuclideanSpace.single ic (1 : ℂ)‖ = 1 by simp [EuclideanSpace.single, PiLp.norm_single], mul_one]
    have hEqU : U_vec = fun q' => ∑ ic : Fin n × Fin 2, inj ic (U (c₀ + (b : ℝ) • q'.1, q'.2) ic.1 ic.2) := by
      funext q'; ext ic; simp [U_vec, inj, eucl_sum_apply, EuclideanSpace.single, PiLp.single_apply]
    have hInjSm (ic : Fin n × Fin 2) :
        ContDiffAt ℝ d' (fun q' : E n × Ang => inj ic (U (c₀ + (b : ℝ) • q'.1, q'.2) ic.1 ic.2)) q :=
      ((inj ic).contDiff.comp_contDiffOn (hUentry ic.1 ic.2).1.1).contDiffAt (opΩu.mem_nhds hq) |>.of_le (by exact_mod_cast hdQ)
    rw [hEqU, iteratedFDeriv_fun_sum_apply (fun ic _ => hInjSm ic)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n × Fin 2 => D_U1 * gap) fun ic _ => ?_).trans_eq ?_)
    · exact ((inj ic).norm_iteratedFDeriv_comp_left (((hUentry ic.1 ic.2).1.1.contDiffAt (opΩu.mem_nhds hq)).of_le (by exact_mod_cast hdQ)) le_rfl).trans
        ((mul_le_mul (hInjNorm ic) ((hUentry ic.1 ic.2).2 d' hd1 hdQ q hq) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, M_dU]; ring
  have hMat2Eq (q : E n × Ang) : mat2OfVec (U_vec q) = U (c₀ + (b : ℝ) • q.1, q.2) := by ext i c; rfl
  have hRes := hGradSpec opΩu Subset.rfl ⟨1, one_pos⟩ (b : ℂ) gap (by rw [Complex.norm_real, Real.norm_of_nonneg b.property.le]; exact hb1)
    hgap hgap1 (fun q => Qop (c₀ + (b : ℝ) • q.1, q.2)) Q_cut
    (fun q => R (c₀ + (b : ℝ) • q.1, q.2)) (fun q => L (c₀ + (b : ℝ) • q.1, q.2))
    (fun q => B (c₀ + (b : ℝ) • q.1, q.2)) U_vec
    hQcutSpec hRjet (fun r a => (hLjet r a).1) (fun l => (hBjet l).1) hUvecSm
    (fun q hq => by rw [hMat2Eq q]; exact (hULow q hq).1)
    (fun q hq => by rw [hMat2Eq q]; exact (hULow q hq).2)
    (fun q hq u hu v hv => by rw [hMat2Eq q]; exact hResGap q hq u hu v hv)
    hUvec0 hUvecD
  -- Identify `fs.get t (c₀ + b • q.1, q.2)` with `(normalizedCoefficients ...).get t` via `materialCoefficients_eval`!
  have hGetEq (q : E n × Ang) (t : Fin (S_ord + 1)) :
      (fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) =
      (normalizedCoefficients (Qop (c₀ + (b : ℝ) • q.1, q.2)) (R (c₀ + (b : ℝ) • q.1, q.2))
        (L (c₀ + (b : ℝ) • q.1, q.2)) (B (c₀ + (b : ℝ) • q.1, q.2)) 1
        (mat2OfVec (U_vec q)) (b : ℂ) S_ord).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩ := by
    rw [hMat2Eq q]
    have hEv := materialCoefficients_eval Qop R L B 1 U (fun _ => (b : ℂ)) S_ord (c₀ + (b : ℝ) • q.1, q.2)
    have hIdx : t.val < (fs.map (fun f => f (c₀ + (b : ℝ) • q.1, q.2))).length := by
      rw [List.length_map, materialCoefficients_length]; exact t.isLt
    calc
      (fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2)
          = (fs.map (fun f => f (c₀ + (b : ℝ) • q.1, q.2)))[t.val]'hIdx := by simp [List.getElem_map]
      _ = (normalizedCoefficients (Qop (c₀ + (b : ℝ) • q.1, q.2)) (R (c₀ + (b : ℝ) • q.1, q.2))
            (L (c₀ + (b : ℝ) • q.1, q.2)) (B (c₀ + (b : ℝ) • q.1, q.2)) 1
            (U (c₀ + (b : ℝ) • q.1, q.2)) (b : ℂ) S_ord)[t.val]'(by rw [normalizedCoefficients_length]; exact t.isLt) := by
            have hOpt : (fs.map (fun f => f (c₀ + (b : ℝ) • q.1, q.2)))[t.val]? =
                (normalizedCoefficients (Qop (c₀ + (b : ℝ) • q.1, q.2)) (R (c₀ + (b : ℝ) • q.1, q.2))
                  (L (c₀ + (b : ℝ) • q.1, q.2)) (B (c₀ + (b : ℝ) • q.1, q.2)) 1
                  (U (c₀ + (b : ℝ) • q.1, q.2)) (b : ℂ) S_ord)[t.val]? := by
              dsimp only [fs]; rw [hEv]
            rw [List.getElem?_eq_getElem hIdx,
              List.getElem?_eq_getElem (by rw [normalizedCoefficients_length]; exact t.isLt)] at hOpt
            exact Option.some.inj hOpt
      _ = _ := rfl
  refine ⟨fun q hq t i => ?_, fun t i => jetBudget_congr opΩu Subset.rfl (hRes.2 t i) fun q _ => by rw [hGetEq q t]⟩
  rw [hGetEq q t]
  have hGr := hRes.1 q hq
  -- Any element of a `GradedCoefficients` list of length `S_ord + 1` has `totalDegree ≤ 3 * S_ord`!
  have hMemDeg : ∀ (l : List (Fin n → MvPolynomial (Fin n) ℂ)), GradedCoefficients l →
      ∀ f ∈ l, (f i).totalDegree ≤ 3 * (l.length - 1) := by
    intro l
    induction l with
    | nil => intro _ _ hf; simp at hf
    | cons hd tl ih =>
      intro hG f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · simpa only [List.length_cons, Nat.add_sub_cancel] using hG.1 i
      · exact (ih hG.2 f htl).trans (by simp only [List.length_cons]; omega)
  have hL := normalizedCoefficients_length (Qop (c₀ + (b : ℝ) • q.1, q.2)) (R (c₀ + (b : ℝ) • q.1, q.2))
    (L (c₀ + (b : ℝ) • q.1, q.2)) (B (c₀ + (b : ℝ) • q.1, q.2)) 1 (mat2OfVec (U_vec q)) (b : ℂ) S_ord
  have hD := hMemDeg _ hGr _ (List.get_mem _ ⟨t.val, by rw [hL]; exact t.isLt⟩)
  simpa only [hL, Nat.add_sub_cancel] using hD

end HistoryGradeMatchedJets

#print axioms exists_canonicalCarrierRightInverse_jet_bound
#print axioms exists_room_history_gradeMatched_jets

end CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
