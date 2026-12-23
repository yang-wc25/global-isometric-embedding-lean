import CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets

/-!
# Zero-`Coefficients/` Whitened Operator Cut-Space Jets & Grade-Matched History Jets (`Neon2MainRoomHistoryJets`)

Pure zero-`Coefficients/` module discharging EVERY remaining history-jet input of
`Neon2MainRoomHomotopy.room_monomial_homotopy_from_taylorCoeff` and
`Neon2MainRoomHomotopy.exists_room_sourceProjection_price` from pure Stage-A room bounds:

1. **Section 1 — Explicit Cut-Space Operator `Q_cut k d` & Pure Stage-A `M_Q`**:
   - Constant finite-dimensional CLMs `matPolyApplyCLM`, `constMatMulXCLM`, `constMatPderivCLM`,
     and `envelopeCutOp` encoding `materialStressOperator 1 H ...` directly on `Fin n → CutSpace n d`.
   - `nativeSource_iteratedFDeriv_eq`: exact multilinear pullback expansion of
     `iteratedFDeriv ℝ m (q ∘ W.symm) (W z)` along `nativeBack H`.
   - `exists_room_whitenedOperator_cut_jet_bound`: builds `Q_cut k d` matching
     `nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ) k` on `RowDegree d`,
     with pure Stage-A `JetBudget Q_quad ⟨1, one_pos⟩` bound `M_Q`!
2. **Section 2 — `canonicalCarrierRightInverse` Jets (`M_R`), Slow-Derivative `U` Jets (`M_dU * gap`),
   and Grade-Matched History Jets (`exists_room_history_gradeMatched_jets`)**:
   - `exists_canonicalCarrierRightInverse_jet_bound`: applies `iteratedFDeriv_resolvent_bound` to
     `carrierCokernelGram (Complex.I • car) L` from the uniform cokernel floor `c_cok > 0`, giving
     pure Stage-A `JetBudget Q_quad ⟨1, one_pos⟩` bound `M_R`.
   - `exists_room_history_gradeMatched_jets`: invokes `exists_normalizedCoefficients_gradeMatched_jet_bound`
     to deliver BOTH `GradedCoefficients` AND `JetBudget Q_quad ⟨1, one_pos⟩` of
     `polyCutVec (3 * S_ord) ((fs.get t) (c₀ + b • q.1, q.2) i)` with pure Stage-A
     `C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)`!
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

namespace CriticalEmbedding.Feedback.Neon2MainRoomWhitenedCutJets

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

/-! ## Section 1: Cut-Space Operator CLMs & Pure Stage-A `M_Q` for `nativeWhitenedOperator` -/

section WhitenedOperatorCut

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

private theorem spatial_iteratedFDeriv_eval_unit_jetBudget {n : ℕ} {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : Pos} {O_big : Set (E n)} (opO : IsOpen O_big)
    {c₀ : E n} {f : E n → V} {k K_j : ℕ} {M_f : ℝ}
    (hf : ForcingJet (k + K_j) b O_big O_big f M_f)
    (word : Fin k → Fin n)
    {Ω_u Z_u : Set (E n × Ang)} (opΩ : IsOpen Ω_u) (hZΩ : Z_u ⊆ Ω_u)
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big) :
    JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
      (fun q : E n × Ang =>
        (b : ℝ) ^ k • iteratedFDeriv ℝ k f (c₀ + (b : ℝ) • q.1)
          (fun l : Fin k => EuclideanSpace.basisFun (Fin n) ℝ (word l))) M_f := by
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let ev : (E n [×k]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V (fun l => e₀ (word l))
  have hEvNorm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    calc
      ‖T (fun l => e₀ (word l))‖ ≤ ‖T‖ * ∏ l : Fin k, ‖e₀ (word l)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [e₀]
  let φ : E n × Ang → E n := fun q => c₀ + (b : ℝ) • q.1
  have hφSm : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_fst.const_smul (b : ℝ))
  let L_aff : E n × Ang →L[ℝ] E n := (b : ℝ) • ContinuousLinearMap.fst ℝ (E n) Ang
  have hLnorm : ‖L_aff‖ ≤ (b : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ b.property.le fun q => ?_
    change ‖(b : ℝ) • q.1‖ ≤ (b : ℝ) * ‖q‖
    rw [norm_smul, Real.norm_of_nonneg b.property.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le q) b.property.le
  have hIterSm : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k f) O_big := fun x hx =>
    ((hf.smooth.contDiffAt (opO.mem_nhds hx)).iteratedFDeriv_right (m := ∞) (i := k) (by simp)).contDiffWithinAt
  have hSm : ContDiffOn ℝ ∞ (fun q : E n × Ang => (b : ℝ) ^ k • ev (iteratedFDeriv ℝ k f (φ q))) Ω_u :=
    contDiffOn_const.smul (ev.contDiff.comp_contDiffOn (hIterSm.comp hφSm.contDiffOn hMaps))
  refine ⟨hSm.of_le (by simp), hf.budget.2.1, fun j hj q hq => ?_⟩
  rw [one_pow, one_mul]
  have hAt : ContDiffAt ℝ j (fun q' : E n × Ang => ev (iteratedFDeriv ℝ k f (φ q'))) q :=
    ((ev.contDiff.comp_contDiffOn (hIterSm.comp hφSm.contDiffOn hMaps)).contDiffAt
      (opΩ.mem_nhds (hZΩ hq))).of_le (by simp)
  change ‖iteratedFDeriv ℝ j (fun q' : E n × Ang => (b : ℝ) ^ k • ev (iteratedFDeriv ℝ k f (φ q'))) q‖ ≤ M_f
  rw [iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_of_nonneg (pow_nonneg b.property.le k)]
  have hCompEv := ev.iteratedFDeriv_comp_left
    ((hIterSm.comp hφSm.contDiffOn hMaps).contDiffAt (opΩ.mem_nhds (hZΩ hq))) (i := j) (by simp)
  change (b : ℝ) ^ k * ‖iteratedFDeriv ℝ j (ev ∘ (iteratedFDeriv ℝ k f ∘ φ)) q‖ ≤ M_f
  rw [hCompEv]
  have hEvLe : ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q)‖ ≤
      ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ := by
    calc
      _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hEvNorm (norm_nonneg _)
      _ = _ := one_mul _
  have hAffEq : iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q =
      (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)).compContinuousLinearMap (fun _ : Fin j => L_aff) := by
    have hD : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k f) (φ q) := hIterSm.contDiffAt (opO.mem_nhds (hMaps (hZΩ hq)))
    let g_shift : E n → (E n [×k]→L[ℝ] V) := fun y => iteratedFDeriv ℝ k f (c₀ + y)
    have hgShiftAt : ContDiffAt ℝ ∞ g_shift (L_aff q) := by
      have h1 : ContDiffAt ℝ ∞ (fun y : E n => c₀ + y) (L_aff q) := (contDiff_const.add contDiff_id).contDiffAt
      have h2 : c₀ + L_aff q = φ q := rfl
      exact (h2 ▸ hD).comp (L_aff q) h1
    have hCompL := iteratedFDeriv_comp_clm_right_at L_aff (f := g_shift) (k := j) hgShiftAt
    have hEqF : iteratedFDeriv ℝ k f ∘ φ = g_shift ∘ L_aff := funext fun _ => rfl
    rw [hEqF, hCompL]
    congr 1
    exact iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := iteratedFDeriv ℝ k f) j c₀ (L_aff q)
  have hNormComp : ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ ≤
      (b : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by
    rw [hAffEq]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)) (fun _ : Fin j => L_aff)
    have hP : (∏ _i : Fin j, ‖L_aff‖) ≤ (b : ℝ) ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg L_aff) hLnorm j
    have hTow : ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ = ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by
      rw [norm_iteratedFDeriv_iteratedFDeriv]
    rw [← hTow]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ * ∏ _i : Fin j, ‖L_aff‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ * (b : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = (b : ℝ) ^ j * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ := mul_comm _ _
  calc
    (b : ℝ) ^ k * ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q)‖
        ≤ (b : ℝ) ^ k * ((b : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖) :=
          mul_le_mul_of_nonneg_left (hEvLe.trans hNormComp) (pow_nonneg b.property.le k)
    _ = (b : ℝ) ^ (j + k) * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by rw [pow_add]; ring
    _ ≤ M_f := hf.budget.2.2 (j + k) (by omega) (φ q) (hMaps (hZΩ hq))

variable {n : ℕ}

private local instance cutSpaceNorm (m : ℕ) : NormedAddCommGroup (CutSpace n m) := inferInstance
private local instance cutSpaceRealSpace (m : ℕ) : NormedSpace ℝ (CutSpace n m) := inferInstance
private local instance cutRowNorm (m : ℕ) : NormedAddCommGroup (Fin n → CutSpace n m) := inferInstance
private local instance cutRowRealSpace (m : ℕ) : NormedSpace ℝ (Fin n → CutSpace n m) := inferInstance
private local instance cutMatNorm (m : ℕ) : NormedAddCommGroup (Fin n → Fin n → CutSpace n m) := inferInstance
private local instance cutMatRealSpace (m : ℕ) : NormedSpace ℝ (Fin n → Fin n → CutSpace n m) := inferInstance
private local instance cutRowCLMNorm (d₁ d₂ : ℕ) :
    NormedAddCommGroup ((Fin n → CutSpace n d₁) →L[ℝ] (Fin n → CutSpace n d₂)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance cutRowCLMSpace (d₁ d₂ : ℕ) :
    NormedSpace ℝ ((Fin n → CutSpace n d₁) →L[ℝ] (Fin n → CutSpace n d₂)) :=
  ContinuousLinearMap.toNormedSpace
private local instance cutMatCLMNorm (d₁ d₂ d₃ : ℕ) :
    NormedAddCommGroup ((Fin n → Fin n → CutSpace n d₁) →L[ℝ]
      ((Fin n → CutSpace n d₂) →L[ℝ] (Fin n → CutSpace n d₃))) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance cutMatCLMOpNorm (d₁ d₂ d₃ : ℕ) :
    Norm ((Fin n → Fin n → CutSpace n d₁) →L[ℝ]
      ((Fin n → CutSpace n d₂) →L[ℝ] (Fin n → CutSpace n d₃))) :=
  ContinuousLinearMap.hasOpNorm
private local instance cutMatCLMSpace (d₁ d₂ d₃ : ℕ) :
    NormedSpace ℝ ((Fin n → Fin n → CutSpace n d₁) →L[ℝ]
      ((Fin n → CutSpace n d₂) →L[ℝ] (Fin n → CutSpace n d₃))) :=
  ContinuousLinearMap.toNormedSpace
private local instance cutConstMatNorm : NormedAddCommGroup (Fin n → Fin n → ℂ) := inferInstance
private local instance cutConstMatSpace : NormedSpace ℝ (Fin n → Fin n → ℂ) := inferInstance
private local instance cutConstMatCLMNorm (d₁ d₂ : ℕ) :
    NormedAddCommGroup ((Fin n → Fin n → ℂ) →L[ℝ]
      ((Fin n → CutSpace n d₁) →L[ℝ] (Fin n → CutSpace n d₂))) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance cutHessCLMNorm (d₁ d₂ : ℕ) :
    NormedAddCommGroup (HessVec n →L[ℝ]
      ((Fin n → CutSpace n d₁) →L[ℝ] (Fin n → CutSpace n d₂))) :=
  ContinuousLinearMap.toNormedAddCommGroup

private def matPolyApplyCLM (d₁ d₂ : ℕ) :
    (Fin n → Fin n → CutSpace n d₁) →L[ℝ]
      ((Fin n → CutSpace n d₂) →L[ℝ] (Fin n → CutSpace n (d₁ + d₂))) :=
  let applyA (A : Fin n → Fin n → CutSpace n d₁) :
      (Fin n → CutSpace n d₂) →L[ℝ] (Fin n → CutSpace n (d₁ + d₂)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v a => ∑ l : Fin n, polyMulBilin d₁ d₂ (A a l) (v l)
        map_add' := fun v₁ v₂ => by ext a e; simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext a e; simp [map_smul, Finset.smul_sum] }
  LinearMap.toContinuousLinearMap
    { toFun := applyA
      map_add' := fun A₁ A₂ => by
        apply ContinuousLinearMap.ext; intro v; ext a e
        simp [applyA, map_add, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext; intro v; ext a e
        simp [applyA, map_smul, Finset.smul_sum] }

private lemma matPolyApplyCLM_apply {d₁ d₂ : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
    (hM : ∀ a l, (M a l).totalDegree ≤ d₁)
    (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : RowDegree d₂ f) :
    RowDegree (d₁ + d₂) (polyApply M f) ∧
    ∀ a : Fin n,
      matPolyApplyCLM d₁ d₂ (fun a l => polyCutVec d₁ (M a l)) (fun l => polyCutVec d₂ (f l)) a =
        polyCutVec (d₁ + d₂) (polyApply M f a) := by
  refine ⟨fun a => (totalDegree_finset_sum _ _).trans (Finset.sup_le fun l _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hM a l) (hf l))), fun a => ?_⟩
  change ∑ l : Fin n, polyMulBilin d₁ d₂ (polyCutVec d₁ (M a l)) (polyCutVec d₂ (f l)) =
    polyCutVec (d₁ + d₂) (∑ l : Fin n, M a l * f l)
  rw [polyCutVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [polyMulBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    cutSpaceEquiv_polyCutVec (hM a l), cutSpaceEquiv_polyCutVec (hf l)]

private def constMatMulXCLM (d : ℕ) (i : Fin n) :
    (Fin n → Fin n → ℂ) →L[ℝ] ((Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (1 + d))) :=
  let liftM : (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → CutSpace n 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M a l => polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * M a l) * X i)
        map_add' := fun M₁ M₂ => by
          ext a l e; simp [mul_add, add_mul, polyCutVec_add]
        map_smul' := fun c M => by
          ext a l e
          simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, polyCutVec_apply]
          have hEq : C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * ((c : ℂ) * M a l)) * X i =
              C (c : ℂ) * (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * M a l) * X i) := by
            rw [show Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * ((c : ℂ) * M a l) =
                (c : ℂ) * (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * M a l) by ring,
              map_mul, mul_assoc]
          rw [hEq, coeff_C_mul, PiLp.smul_apply, Complex.real_smul, polyCutVec_apply] }
  (matPolyApplyCLM 1 d).comp liftM

private def polyPderivIntoCLM (d : ℕ) (i : Fin n) : CutSpace n d →L[ℝ] CutSpace n (1 + d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => polyCutVec (1 + d) (pderiv i (cutSpaceEquiv n d v).val)
      map_add' := fun u v => by rw [map_add, Submodule.coe_add, map_add, polyCutVec_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower,
          smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul, polyCutVec_smul_complex, Complex.coe_smul] }

private def constMatPderivCLM (d : ℕ) (i : Fin n) :
    (Fin n → Fin n → ℂ) →L[ℝ] ((Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (1 + d))) :=
  let applyM (M : Fin n → Fin n → ℂ) :
      (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (1 + d)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v a => ∑ l : Fin n,
          ((Real.sqrt (2 * (1 : ℝ)) : ℂ) * M a l) • polyPderivIntoCLM d i (v l)
        map_add' := fun v₁ v₂ => by ext a e; simp [map_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          funext a
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ =>
            smul_comm ((Real.sqrt (2 * (1 : ℝ)) : ℂ) * M a l) c (polyPderivIntoCLM d i (v l)) }
  LinearMap.toContinuousLinearMap
    { toFun := applyM
      map_add' := fun M₁ M₂ => by
        apply ContinuousLinearMap.ext; intro v; ext a e
        simp [applyM, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        apply ContinuousLinearMap.ext; intro v; funext a
        change ∑ l : Fin n, ((Real.sqrt (2 * (1 : ℝ)) : ℂ) * (c • M a l)) • polyPderivIntoCLM d i (v l) =
          c • ∑ l : Fin n, ((Real.sqrt (2 * (1 : ℝ)) : ℂ) * M a l) • polyPderivIntoCLM d i (v l)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Complex.real_smul, ← Complex.coe_smul c, smul_smul]
        congr 1; ring }

private def cutEmbedRowCLM {d₁ d₂ : ℕ} (hD : d₁ ≤ d₂) :
    (Fin n → CutSpace n d₁) →L[ℝ] (Fin n → CutSpace n d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v a => cutEmbed hD (v a)
      map_add' := fun v₁ v₂ => by ext a e; simp [map_add]
      map_smul' := fun c v => by ext a e; simp [map_smul] }

private def envelopeCutOp (d : ℕ) (i : Fin n) (H : HessVec n) :
    (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (d + 1)) :=
  let derivPart : (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (d + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v a => (Real.sqrt (2 * (1 : ℝ)) : ℂ) •
          (cutEmbed (show 1 + d ≤ d + 1 by omega) (polyPderivIntoCLM d i (v a)))
        map_add' := fun v₁ v₂ => by ext a e; simp [map_add, smul_add]
        map_smul' := fun c v => by
          funext a
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
          exact smul_comm (Real.sqrt (2 * (1 : ℝ)) : ℂ) c _ }
  let phasePart : (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (d + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v a =>
          cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H (i, r)) * X r)) (v a))
        map_add' := fun v₁ v₂ => by ext a e; simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by ext a e; simp [map_smul, Finset.smul_sum] }
  derivPart + phasePart

private def envelopePhaseCLM (d : ℕ) (i : Fin n) :
    HessVec n →L[ℝ] ((Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (d + 1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H =>
        LinearMap.toContinuousLinearMap
          { toFun := fun v a =>
              cutEmbed (show 1 + d ≤ d + 1 by omega)
                (∑ r : Fin n, polyMulBilin 1 d
                  (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H (i, r)) * X r)) (v a))
            map_add' := fun v₁ v₂ => by ext a e; simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by ext a e; simp [map_smul, Finset.smul_sum] }
      map_add' := fun H₁ H₂ => by
        apply ContinuousLinearMap.ext; intro v; funext a
        change cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * (H₁ + H₂) (i, r)) * X r)) (v a)) =
          cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H₁ (i, r)) * X r)) (v a)) +
          cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H₂ (i, r)) * X r)) (v a))
        rw [← map_add, ← Finset.sum_add_distrib]
        refine congrArg (cutEmbed (show 1 + d ≤ d + 1 by omega)) ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ContinuousLinearMap.add_apply, ← map_add]
        refine congrArg (fun p => polyMulBilin 1 d p (v a)) ?_
        ext e'; simp [mul_add, add_mul, polyCutVec_add]
      map_smul' := fun c H => by
        apply ContinuousLinearMap.ext; intro v; funext a
        change cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * (c • H) (i, r)) * X r)) (v a)) =
          c • cutEmbed (show 1 + d ≤ d + 1 by omega)
            (∑ r : Fin n, polyMulBilin 1 d
              (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H (i, r)) * X r)) (v a))
        rw [← map_smul, Finset.smul_sum]
        refine congrArg (cutEmbed (show 1 + d ≤ d + 1 by omega)) ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ContinuousLinearMap.smul_apply, ← map_smul]
        refine congrArg (fun p => polyMulBilin 1 d p (v a)) ?_
        ext e'
        simp only [polyCutVec_apply, PiLp.smul_apply, Complex.real_smul]
        have hEq : C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * ((c : ℂ) * H (i, r))) * X r =
            C (c : ℂ) * (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H (i, r)) * X r) := by
          rw [show Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * ((c : ℂ) * H (i, r)) =
              (c : ℂ) * (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H (i, r)) by ring,
            map_mul, mul_assoc]
        rw [hEq, coeff_C_mul] }

private lemma pderiv_totalDegree_le {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro e he
  have nz := mem_support_iff.mp he
  rw [coeff_pderiv] at nz
  have raw : p.coeff (e + Finsupp.single i 1) ≠ 0 := fun zero => nz (by rw [zero, zero_mul])
  have h := le_totalDegree (mem_support_iff.mpr raw)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
  have shift : (∑ j : Fin n, (e + Finsupp.single i 1 : Fin n →₀ ℕ) j) = (∑ j, e j) + 1 := by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  omega

private lemma envelopeCutOp_apply {d : ℕ} (i : Fin n) (H : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : RowDegree d f) (a : Fin n) :
    envelopeCutOp d i (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2)) (fun l => polyCutVec d (f l)) a =
      polyCutVec (d + 1) (envelopeRow 1 H i (f a)) := by
  have hPdeg : (pderiv i (f a)).totalDegree ≤ 1 + d :=
    ((pderiv_totalDegree_le (f a) i).trans (hf a)).trans (by omega)
  have h1 : (Real.sqrt (2 * (1 : ℝ)) : ℂ) •
      (cutEmbed (show 1 + d ≤ d + 1 by omega) (polyPderivIntoCLM d i (polyCutVec d (f a)))) =
      polyCutVec (d + 1) (C (Real.sqrt (2 * (1 : ℝ)) : ℂ) * pderiv i (f a)) := by
    simp only [polyPderivIntoCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      cutSpaceEquiv_polyCutVec (hf a), cutEmbed_polyCutVec _ hPdeg, polyCutVec_C_mul]
  have h2 : cutEmbed (show 1 + d ≤ d + 1 by omega)
      (∑ r : Fin n, polyMulBilin 1 d
        (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H i r) * X r)) (polyCutVec d (f a))) =
      polyCutVec (d + 1) (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * linearPhaseRow (H i) * f a) := by
    have hSumEq : (∑ r : Fin n, polyMulBilin 1 d
        (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H i r) * X r)) (polyCutVec d (f a))) =
        polyCutVec (1 + d) (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * linearPhaseRow (H i) * f a) := by
      unfold linearPhaseRow
      rw [Finset.mul_sum, Finset.sum_mul, polyCutVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hDegX : (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H i r) * X r).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])
      simp only [polyMulBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        cutSpaceEquiv_polyCutVec hDegX, cutSpaceEquiv_polyCutVec (hf a)]
      congr 1; rw [map_mul]; ring
    have hTotDeg : (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * linearPhaseRow (H i) * f a).totalDegree ≤ 1 + d := by
      have h1' : (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * linearPhaseRow (H i)).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using linearPhaseRow_degree (H i))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add h1' (hf a))
    rw [hSumEq, cutEmbed_polyCutVec _ hTotDeg]
  unfold envelopeCutOp
  change (Real.sqrt (2 * (1 : ℝ)) : ℂ) •
      (cutEmbed (show 1 + d ≤ d + 1 by omega) (polyPderivIntoCLM d i (polyCutVec d (f a)))) +
    cutEmbed (show 1 + d ≤ d + 1 by omega)
      (∑ r : Fin n, polyMulBilin 1 d
        (polyCutVec 1 (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ * H i r) * X r)) (polyCutVec d (f a))) =
    polyCutVec (d + 1) (envelopeRow 1 H i (f a))
  rw [h1, h2, ← polyCutVec_add]
  rfl

private lemma continuousMultilinear_apply_sum_fin_clean {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) W)
    (c : Fin m → Fin n → ℝ) (v : Fin n → V) :
    M (fun l : Fin m => ∑ r : Fin n, c l r • v r) =
      ∑ w : Fin m → Fin n, (∏ l : Fin m, c l (w l)) • M (fun l => v (w l)) := by
  classical
  have hGen : ∀ (k : ℕ) (hk : k ≤ m) (g : Fin m → V),
      M (fun l : Fin m => if l.val < k then ∑ r : Fin n, c l r • v r else g l) =
        ∑ w : Fin k → Fin n, (∏ j : Fin k, c ⟨j.val, by omega⟩ (w j)) •
          M (fun l => if h : l.val < k then v (w ⟨l.val, h⟩) else g l) := by
    intro k
    induction k with
    | zero =>
      intro _ g
      simp only [Nat.not_lt_zero, ↓reduceIte, ↓reduceDIte, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      have hU : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
        ext w; simp [funext_iff]
      rw [hU, Finset.sum_singleton]
    | succ k ih =>
      intro hk g
      let iK : Fin m := ⟨k, hk⟩
      have hUpd : (fun l : Fin m => if l.val < k + 1 then ∑ r : Fin n, c l r • v r else g l) =
          Function.update (fun l : Fin m => if l.val < k then ∑ r : Fin n, c l r • v r else g l)
            iK (∑ r : Fin n, c iK r • v r) := by
        funext l
        by_cases hEq : l = iK
        · subst hEq; simp [iK]
        · rw [Function.update_of_ne hEq]
          have hNe : l.val ≠ k := fun h => hEq (Fin.ext h)
          have hIff : l.val < k + 1 ↔ l.val < k := by omega
          simp [hIff]
      rw [hUpd]
      change M.toMultilinearMap _ = _
      rw [M.toMultilinearMap.map_update_sum]
      have hEach (r : Fin n) :
          M.toMultilinearMap (Function.update (fun l : Fin m => if l.val < k then ∑ r' : Fin n, c l r' • v r' else g l)
            iK (c iK r • v r)) =
          c iK r • ∑ w : Fin k → Fin n, (∏ j : Fin k, c ⟨j.val, by omega⟩ (w j)) •
            M (fun l => if h : l.val < k then v (w ⟨l.val, h⟩) else Function.update g iK (v r) l) := by
        rw [M.toMultilinearMap.map_update_smul]
        congr 1
        have hEqG : Function.update (fun l : Fin m => if l.val < k then ∑ r' : Fin n, c l r' • v r' else g l) iK (v r) =
            fun l : Fin m => if l.val < k then ∑ r' : Fin n, c l r' • v r' else Function.update g iK (v r) l := by
          funext l
          by_cases hEq : l = iK
          · subst hEq; simp [iK]
          · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
        rw [hEqG]
        exact ih (Nat.le_of_succ_le hk) (Function.update g iK (v r))
      simp_rw [hEach, Finset.smul_sum, smul_smul]
      -- Reindex `(Fin n) × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n)` via `Fin.snoc`
      let eSnoc : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun w => (Fin.init w, w (Fin.last k))
          left_inv := fun ⟨w, r⟩ => Prod.ext (by ext j; simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
          right_inv := fun w => Fin.snoc_init_self w }
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eSnoc]
      refine Finset.sum_congr rfl fun ⟨w, r⟩ _ => ?_
      let wSnoc : Fin (k + 1) → Fin n := Fin.snoc w r
      have hProd : ∏ j : Fin (k + 1), c ⟨j.val, by omega⟩ (wSnoc j) =
          c iK r * ∏ j : Fin k, c ⟨j.val, by omega⟩ (w j) := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · change c iK (Fin.snoc (α := fun _ => Fin n) w r (Fin.last k)) = c iK r
          rw [Fin.snoc_last]
        · refine Finset.prod_congr rfl fun j _ => ?_
          change c ⟨j.val, _⟩ (Fin.snoc (α := fun _ => Fin n) w r j.castSucc) = c ⟨j.val, _⟩ (w j)
          rw [Fin.snoc_castSucc]
      have hArg : (fun l : Fin m => if h : l.val < k + 1 then v (wSnoc ⟨l.val, h⟩) else g l) =
          (fun l : Fin m => if h : l.val < k then v (w ⟨l.val, h⟩) else Function.update g iK (v r) l) := by
        funext l
        by_cases hlt : l.val < k
        · have hlt1 : l.val < k + 1 := by omega
          simp only [hlt, hlt1, ↓reduceDIte]
          congr 1
          have : (⟨l.val, hlt1⟩ : Fin (k + 1)) = (⟨l.val, hlt⟩ : Fin k).castSucc := rfl
          change Fin.snoc (α := fun _ => Fin n) w r ⟨l.val, hlt1⟩ = w ⟨l.val, hlt⟩
          rw [this, Fin.snoc_castSucc]
        · by_cases hEq : l = iK
          · subst hEq
            simp only [iK, lt_self_iff_false, ↓reduceDIte, Nat.lt_succ_self, Function.update_self]
            congr 1
            change Fin.snoc (α := fun _ => Fin n) w r (Fin.last k) = r
            rw [Fin.snoc_last]
          · have hNe : l.val ≠ k := fun h => hEq (Fin.ext h)
            have hNot1 : ¬ l.val < k + 1 := by omega
            simp [hlt, hNot1, Function.update_of_ne hEq]
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      change ((c iK r * ∏ j : Fin k, c ⟨j.val, by omega⟩ (w j)) •
          M (fun l : Fin m => if h : l.val < k then v (w ⟨l.val, h⟩) else Function.update g iK (v r) l)) =
        (∏ j : Fin (k + 1), c ⟨j.val, by omega⟩ (wSnoc j)) •
          M (fun l : Fin m => if h : l.val < k + 1 then v (wSnoc ⟨l.val, h⟩) else g l)
      rw [hProd, hArg]
  have hFull := hGen m le_rfl (fun _ => 0)
  simpa only [Fin.is_lt, ↓reduceIte, ↓reduceDIte] using hFull

private lemma nativeSource_iteratedFDeriv_eq {m : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef)
    {q : E n → ℂ} {z : E n} (hqAt : ContDiffAt ℝ ∞ q z) (word : Fin m → Fin n) :
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    iteratedFDeriv ℝ m (nativeSource H (fun y => fun (_ _ : Unit) => q y) · () ())
      (nativeForwardPoint H z) (fun l => e₀ (word l)) =
    ∑ w' : Fin m → Fin n, ((∏ l : Fin m, nativeBack H (w' l) (word l)) : ℝ) •
      iteratedFDeriv ℝ m q z (fun l => e₀ (w' l)) := by
  intro e₀
  let W := physicalCoframe H hs hp
  have hFun : (fun y : E n => nativeSource H (fun y' => fun (_ _ : Unit) => q y') y () ()) =
      q ∘ W.symm.toContinuousLinearMap := by
    funext y; change q (nativeBackPoint H y) = q (W.symm y); rw [nativeBackPoint_same H hs hp]
  have hPt : nativeForwardPoint H z = W z := nativeForwardPoint_same H hs hp z
  rw [hFun, hPt]
  have hAt : ContDiffAt ℝ ∞ q (W.symm.toContinuousLinearMap (W z)) := by
    simpa only [ContinuousLinearEquiv.coe_coe, W.symm_apply_apply] using hqAt
  rw [iteratedFDeriv_comp_clm_right_at W.symm.toContinuousLinearMap (k := m) hAt,
    ContinuousLinearEquiv.coe_coe, W.symm_apply_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hExp (l : Fin m) : W.symm.toContinuousLinearMap (e₀ (word l)) =
      ∑ r : Fin n, nativeBack H r (word l) • e₀ r := by
    have h1 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W.symm (e₀ (word l)))).symm
    refine h1.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [EuclideanSpace.basisFun_repr, physicalCoframe_basis_back H hs hp (word l) r]
  simp_rw [hExp]
  exact continuousMultilinear_apply_sum_fin_clean (iteratedFDeriv ℝ m q z)
    (fun l r => nativeBack H r (word l)) e₀

/-- Helper: `JetBudget K 1` of a real-valued `fderiv`-bounded spatial field pulled back to `(u, p) ↦ c₀ + b • u`. -/
theorem spatial_forcingJet_unit_eval {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K kOrd : ℕ} {b : Pos} {c₀ : E n} {O_big : Set (E n)} {Ω_u : Set (E n × Ang)}
    (opO : IsOpen O_big) (opΩu : IsOpen Ω_u)
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
    {f : E n → V} {M : ℝ} (hf : ForcingJet (kOrd + K) b O_big O_big f M)
    (word : Fin kOrd → Fin n) :
    JetBudget K ⟨1, one_pos⟩ Ω_u Ω_u
      (fun q : E n × Ang => (b : ℝ) ^ kOrd •
        iteratedFDeriv ℝ kOrd f (c₀ + (b : ℝ) • q.1) (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) M :=
  spatial_iteratedFDeriv_eval_unit_jetBudget opO hf word opΩu Subset.rfl hMaps

/-- Helper: `b ^ s`-weighted order-`(s + 1)` derivative evaluation from `ForcingJet (s + K) b` on `fderiv ℝ f`. -/
theorem spatial_fderiv_forcingJet_unit_eval {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K s : ℕ} {b : Pos} {c₀ : E n} {O_big : Set (E n)} {Ω_u : Set (E n × Ang)}
    (opO : IsOpen O_big) (opΩu : IsOpen Ω_u)
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
    {f : E n → V} {M : ℝ} (hfSm : ContDiffOn ℝ ∞ f O_big)
    (hFd : ForcingJet (s + K) b O_big O_big (fderiv ℝ f) M)
    (word : Fin (s + 1) → Fin n) :
    JetBudget K ⟨1, one_pos⟩ Ω_u Ω_u
      (fun q : E n × Ang => (b : ℝ) ^ s •
        iteratedFDeriv ℝ (s + 1) f (c₀ + (b : ℝ) • q.1) (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) M := by
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let wInit : Fin s → Fin n := fun l => word l.castSucc
  have hBase := spatial_iteratedFDeriv_eval_unit_jetBudget opO hFd wInit opΩu Subset.rfl hMaps
  let evLast : (E n →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (e₀ (word (Fin.last s)))
  have hEvNorm : ‖evLast‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; exact (L.le_opNorm _).trans (by simp [e₀])
  have hApp := jetBudget_increase (jetBudget_clm opΩu Subset.rfl evLast hBase)
    ((mul_le_mul_of_nonneg_right hEvNorm hFd.budget.2.1).trans_eq (one_mul M))
  refine jetBudget_congr opΩu Subset.rfl hApp fun q hq => ?_
  change evLast ((b : ℝ) ^ s • iteratedFDeriv ℝ s (fderiv ℝ f) (c₀ + (b : ℝ) • q.1) (fun l => e₀ (wInit l))) =
    (b : ℝ) ^ s • iteratedFDeriv ℝ (s + 1) f (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))
  rw [map_smul]; congr 1
  change iteratedFDeriv ℝ s (fderiv ℝ f) (c₀ + (b : ℝ) • q.1) (fun l => e₀ (wInit l)) (e₀ (word (Fin.last s))) = _
  rw [iteratedFDeriv_succ_apply_right]
  rfl

/-- **Pure Stage-A `Q_cut k d` & `M_Q` for `nativeWhitenedOperator`**:
Constructs `Q_cut k d : E n × Ang → (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (k + d))`
matching `nativeWhitenedOperator (H (c₀ + b • q.1, q.2)) (c₀ + b • q.1) (car q) (con q) (dir q) (b : ℂ) k`
on `RowDegree d`, with **100% pure Stage-A** `JetBudget Q_quad ⟨1, one_pos⟩` bound `M_Q`! -/
theorem exists_room_whitenedOperator_cut_jet_bound {k : ℕ} {M S Ang : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord Q_quad : ℕ)
    (M_H c_pd M_ξ L_hx M_P M_dP M_incl cG G₀ H₀ : ℝ)
    (hc : 0 < c_pd) (hLhx : 1 ≤ L_hx) (hMP : 0 ≤ M_P) (hMdP : 0 ≤ M_dP) (hMincl : 0 ≤ M_incl)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) :
    ∃ M_Q : ℝ, 0 ≤ M_Q ∧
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
        (b : Pos) (hb1 : (b : ℝ) ≤ 1) (R₀ R_B F₀ E₁ : ℝ),
        let «G» := F ∘ (e.symm : E n → M)
        let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀ hObigSub hSmall
        PhysicalSourceRowGeometry j μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
          O_big O_big b b (S_ord + 2 + Q_quad) cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
        ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
        ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
        ForcingJet Q_quad b O_big O_big graph.inclusion M_incl →
        ∀ (c₀ : E n) (Ω_u : Set (E n × Ang)) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n)),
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
        let rows := fun p : E n × Ang => nativeGraphRows «D» graph basis p.1
        let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
        let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress «G» (rows p)
        let dir := fun (p : E n × Ang) i => physicalKernelSymbol «D».stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))
        let Q := fun q : E n × Ang =>
          nativeWhitenedOperator (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)
            (car (c₀ + (b : ℝ) • q.1, q.2)) (con (c₀ + (b : ℝ) • q.1, q.2))
            (dir (c₀ + (b : ℝ) • q.1, q.2)) (b : ℂ)
        ∃ Q_cut : ∀ (k d : ℕ), (E n × Ang) → (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (k + d)),
          ∀ k, 1 ≤ k → k ≤ S_ord + 2 → ∀ d ≤ 3 * S_ord,
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (Q_cut k d) M_Q ∧
            ∀ q ∈ Ω_u, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
              RowDegree (k + d) (Q q k f) ∧
              ∀ a : Fin n, Q_cut k d q (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q q k f a) := by
  classical
  -- Stage-A pullbacks of `nativeRoot`, `nativeBack`, and `whitenedHessian` on `compactHessXi n M_H c_pd M_ξ`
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
  have hBackSm := (nativeRoot_material_entries H_sym W_hx hHsymSm
    (fun p _ => hessVecToSymMatrix_transpose p.1) (fun p hp => hp.1)).2
  have hWhSm := whitenedHessian_material_entries H_sym W_hx hHsymSm
    (fun p _ => hessVecToSymMatrix_transpose p.1) (fun p hp => hp.1)
  choose M_rt hMrt0 hMrtSpec using fun rc : Fin n × Fin n =>
    exists_compact_pullback_jetBudget (E_dom := E n × Ang) Q_quad hWhxOpen hKhxComp hKhxSub
      (fun p : P_hx => nativeRoot (H_sym p) rc.1 rc.2) (hRootSm rc.1 rc.2) L_hx hLhx
  choose M_bk hMbk0 hMbkSpec using fun rc : Fin n × Fin n =>
    exists_compact_pullback_jetBudget (E_dom := E n × Ang) Q_quad hWhxOpen hKhxComp hKhxSub
      (fun p : P_hx => nativeBack (H_sym p) rc.1 rc.2) (hBackSm rc.1 rc.2) L_hx hLhx
  have hWhVecSm : ContDiffOn ℝ ∞ (fun p : P_hx =>
      (WithLp.toLp 2 (fun rc : Fin n × Fin n => whitenedHessian (H_sym p) rc.1 rc.2) : HessVec n)) W_hx :=
    (EuclideanSpace.equiv (Fin n × Fin n) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
      |>.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun rc => hWhSm rc.1 rc.2)
  obtain ⟨M_wh, hMwh0, hMwhSpec⟩ := exists_compact_pullback_jetBudget (E_dom := E n × Ang) Q_quad
    hWhxOpen hKhxComp hKhxSub _ hWhVecSm L_hx hLhx
  obtain ⟨M_rtMax, hMrtMax⟩ := (Set.finite_range M_rt).bddAbove
  obtain ⟨M_bkMax, hMbkMax⟩ := (Set.finite_range M_bk).bddAbove
  let B_rt : ℝ := max 1 M_rtMax
  let B_bk : ℝ := max 1 M_bkMax
  have hBrt1 : 1 ≤ B_rt := le_max_left _ _
  have hBbk1 : 1 ≤ B_bk := le_max_left _ _
  obtain ⟨_, C_chr, _, hCchr0, hGeoTan⟩ :=
    PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw (k := k) j (S_ord + 2 + Q_quad) cG G₀ H₀ hcG hG₀ hH₀
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j.toLinearMap)
  let K2 : ℝ := (2 : ℝ) ^ Q_quad
  -- Finite Stage-A constant covering all `1 ≤ k ≤ S_ord + 2`, `d ≤ 3 * S_ord`!
  let M_dir0 : ℝ := K2 * (C_mix * M_P) * M_incl
  let M_dir1 : ℝ := (n : ℝ) * (K2 * B_rt * M_dir0)
  let M_car1 : ℝ := K2 * (C_mix * L_hx) * (K2 * M_dP * M_incl)
  let M_drift : ℝ := (n : ℝ) * (K2 * B_bk * M_car1) + (n : ℝ) * (K2 * M_wh * M_dir1)
  let M_polyCar (s : ℕ) : ℝ :=
    ((s + 2).factorial : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ ^ (s + 2) *
      ((n : ℝ) ^ (s + 2) * ((n : ℝ) ^ (s + 2) * (K2 * (K2 * B_bk) ^ (s + 2) *
        (K2 * (C_mix * L_hx) * (K2 * M_dP * M_incl)))))
  let M_polyDir (s : ℕ) : ℝ :=
    ((s + 1).factorial : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ ^ (s + 1) *
      ((n : ℝ) ^ (s + 1) * ((n : ℝ) ^ (s + 1) * (K2 * (K2 * B_bk) ^ (s + 1) *
        ((n : ℝ) * (K2 * B_rt * (K2 * (C_mix * M_P) * M_incl))))))
  let M_polyCon (s : ℕ) : ℝ :=
    (s.factorial : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ ^ s *
      ((n : ℝ) ^ s * ((n : ℝ) ^ s * (K2 * (K2 * B_bk) ^ s *
        (K2 * ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) * M_incl))))
  let M_cut1 (d : ℕ) : ℝ :=
    ∑ i : Fin n, (‖constMatMulXCLM (n := n) d i‖ * ((n : ℝ) ^ 2 * M_drift) +
      ‖constMatPderivCLM (n := n) d i‖ * ((n : ℝ) ^ 2 * M_dir1))
  let M_env (d : ℕ) (i : Fin n) : ℝ :=
    ‖envelopeCutOp (n := n) d i 0‖ + ‖envelopePhaseCLM (n := n) d i‖ * M_wh
  let M_cutHigh (s d : ℕ) : ℝ :=
    ‖matPolyApplyCLM (n := n) (s + 2) d‖ * ((n : ℝ) ^ 2 * M_polyCar s) +
    (∑ i : Fin n, K2 * (‖cutEmbedRowCLM (n := n) (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)‖ *
      (‖matPolyApplyCLM (n := n) (s + 1) (d + 1)‖ * ((n : ℝ) ^ 2 * M_polyDir s))) * M_env d i) +
    ‖cutEmbedRowCLM (n := n) (show s + d ≤ (s + 2) + d by omega)‖ *
      (‖matPolyApplyCLM (n := n) s d‖ * ((n : ℝ) ^ 2 * M_polyCon s))
  let finIdx := Fin (S_ord + 3) × Fin (3 * S_ord + 1)
  let M_each (idx : finIdx) : ℝ :=
    match idx.1.val with
    | 0 => 0
    | 1 => M_cut1 idx.2.val
    | s + 2 => M_cutHigh s idx.2.val
  let M_Q : ℝ := ∑ idx : finIdx, max 0 (M_each idx)
  refine ⟨M_Q, Finset.sum_nonneg fun _ _ => le_max_left _ _, ?_⟩
  intro F e μ hμ hμ1 «D» hDj met O_big opObig hObigSub hMetEq x₀ hx₀ hSmall basis hBasNorm
    b hb1 R₀ R_B F₀ E₁ «G» graph hGeo hHess hPFJ hDFJ hInclFJ c₀ Ω_u opΩu hMaps H ξ
    hHsym hHXMem hHXSm hHXJet rows car con dir Q
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let P_ker : E n → (S →L[ℝ] S) := fun y => metricKernelProjection met («D».row y)
  have hKerEq (y : E n) (hy : y ∈ O_big) (v : S) : «D».kernelPart y v = P_ker y v := by
    simp only [P_ker, NormalMeanChart.kernelPart, hMetEq y hy]; rfl
  let hxRaw : E n × Ang → P_hx := fun q =>
    (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
     ξ (c₀ + (b : ℝ) • q.1, q.2))
  have hRawW : MapsTo hxRaw Ω_u W_hx := fun q hq => by
    refine ⟨?_, mem_univ _⟩
    change (phaseImaginaryWeight (hessVecToSymMatrix (hxRaw q).1)).PosDef
    rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]; exact (hHsym q hq).2
  have hRtJet (r c : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r c) B_rt := by
    have h1 := hMrtSpec (r, c) ⟨1, one_pos⟩ opΩu Subset.rfl hxRaw hHXSm hRawW hHXMem hHXJet
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase h1 ((hMrtMax ⟨(r, c), rfl⟩).trans (le_max_right 1 _))) ?_
    intro q hq; dsimp only [Function.comp_apply, H_sym, hxRaw]; rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]
  have hBkJet (r c : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) r c) B_bk := by
    have h1 := hMbkSpec (r, c) ⟨1, one_pos⟩ opΩu Subset.rfl hxRaw hHXSm hRawW hHXMem hHXJet
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase h1 ((hMbkMax ⟨(r, c), rfl⟩).trans (le_max_right 1 _))) ?_
    intro q hq; dsimp only [Function.comp_apply, H_sym, hxRaw]; rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]
  have hWhJet :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) rc.1 rc.2) : HessVec n)) M_wh := by
    have h1 := hMwhSpec ⟨1, one_pos⟩ opΩu Subset.rfl hxRaw hHXSm hRawW hHXMem hHXJet
    refine jetBudget_congr opΩu Subset.rfl h1 fun q hq => ?_
    ext rc; dsimp only [Function.comp_apply, H_sym, hxRaw, WithLp.ofLp_toLp]; rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1]
  have hWhEntryJet (r c : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) r c) M_wh := by
    let pr : HessVec n →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ
    have hPr : ‖pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v (r, c)
    exact jetBudget_increase (jetBudget_clm opΩu Subset.rfl pr hWhJet)
      ((mul_le_mul_of_nonneg_right hPr hMwh0).trans_eq (one_mul _))
  -- Unit-space `JetBudget` of `q ↦ graph.inclusion (c₀ + b • q.1) (basis a)` (`≤ M_incl`)
  have hInclUnit (a : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a)) M_incl := by
    letI : NormedAddCommGroup ((«D».row x₀).ker →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((«D».row x₀).ker →L[ℝ] S) := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup (((«D».row x₀).ker →L[ℝ] S) →L[ℝ] S) := ContinuousLinearMap.toNormedAddCommGroup
    have h0 := spatial_forcingJet_unit_eval opObig opΩu hMaps (kOrd := 0) (by simpa only [zero_add] using hInclFJ) Fin.elim0
    let evA : ((«D».row x₀).ker →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (basis a)
    have hEvA : ‖evA‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]; exact (L.le_opNorm (basis a)).trans (by change ‖L‖ * ‖(basis a : S)‖ ≤ ‖L‖; rw [hBasNorm a, mul_one])
    have h1 := jetBudget_increase (jetBudget_clm opΩu Subset.rfl evA h0)
      ((mul_le_mul_of_nonneg_right hEvA hMincl).trans_eq (one_mul _))
    refine jetBudget_congr opΩu Subset.rfl h1 fun q _ => ?_
    simp [evA, iteratedFDeriv_zero_apply]
  -- Unit-space `JetBudget` of `q ↦ mixedStressCovector j (ξ (c₀ + b • q.1, q.2)) (toDual (e₀ i))` (`≤ C_mix * L_hx`)
  have hMixXiJet (i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => mixedStressCovector «D».stress (ξ (c₀ + (b : ℝ) • q.1, q.2))
          (InnerProductSpace.toDual ℝ (E n) (e₀ i))) (C_mix * L_hx) := by
    let L_m : P_hx →L[ℝ] StrongDual ℝ S :=
      ((ContinuousLinearMap.compL ℝ S (E n) ℝ).flip
        (contractionKernelCovectorOperator «D».stress.toLinearMap (InnerProductSpace.toDual ℝ (E n) (e₀ i)))).comp
        (ContinuousLinearMap.snd ℝ (HessVec n) (StrongDual ℝ (E n)))
    have hLmNorm : ‖L_m‖ ≤ C_mix := ContinuousLinearMap.opNorm_le_bound _ hCmix0 fun p => by
      change ‖mixedStressCovector «D».stress p.2 (InnerProductSpace.toDual ℝ (E n) (e₀ i))‖ ≤ C_mix * ‖p‖
      rw [hDj]
      have h1 := room_mixedStressCovector_norm_le j p.2 (InnerProductSpace.toDual ℝ (E n) (e₀ i))
      have h2 : ‖InnerProductSpace.toDual ℝ (E n) (e₀ i)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; simp [e₀]
      rw [h2, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_snd_le p) hCmix0)
    exact jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_m hHXJet)
      (mul_le_mul_of_nonneg_right hLmNorm (zero_le_one.trans hLhx))
  -- Product of `m` factors `nativeBack H (w' l) (word l)` has `JetBudget Q_quad 1` with bound `(K2 * B_bk) ^ m`
  have hBkProdJet : ∀ (m : ℕ) (w' word : Fin m → Fin n),
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => (∏ l : Fin m, nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l) (word l)))
        ((K2 * B_bk) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, norm_one] using
        Neon2TransportMenuJets.jetBudget_const Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (1 : ℝ)
    | succ m ih =>
      intro w' word
      have hHead := hBkJet (w' (Fin.last m)) (word (Fin.last m))
      have hTail := ih (fun l => w' l.castSucc) (fun l => word l.castSucc)
      have hMul := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hTail hHead
      refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hMul (le_of_eq (by
        rw [pow_succ]; dsimp only [K2]; ring))) fun q _ => ?_
      change (∏ l : Fin m, nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l.castSucc) (word l.castSucc)) *
          nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' (Fin.last m)) (word (Fin.last m)) = _
      exact (Fin.prod_univ_castSucc (fun l : Fin (m + 1) =>
        nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l) (word l))).symm
  -- Helper: `JetBudget` of `b ^ (s + 1) • matrixTaylor 1 ...` polynomial cut vector (using `nativeSource_iteratedFDeriv_eq`!)
  have hEvalCar (s : ℕ) (hs : s ≤ S_ord) (a i : Fin n) (word : Fin (s + 2) → Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => (b : ℝ) ^ (s + 1) •
          iteratedFDeriv ℝ (s + 2) (fun y => (Complex.I • nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
              (car (c₀ + (b : ℝ) • q.1, q.2)) y) a i)
            (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1))
            (fun l => e₀ (word l)))
        ((n : ℝ) ^ (s + 2) * (K2 * (K2 * B_bk) ^ (s + 2) * (K2 * (C_mix * L_hx) * (K2 * M_dP * M_incl)))) := by
    have hRawTerm (w' : Fin (s + 2) → Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => (∏ l : Fin (s + 2), nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l) (word l)) •
            (Complex.I * ((mixedStressCovector «D».stress (ξ (c₀ + (b : ℝ) • q.1, q.2))
              (InnerProductSpace.toDual ℝ (E n) (e₀ i))
              (((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 2) P_ker (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)))
                (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ)))
          (K2 * (K2 * B_bk) ^ (s + 2) * (K2 * (C_mix * L_hx) * (K2 * M_dP * M_incl))) := by
      have hDFJ' : ForcingJet ((s + 1) + Q_quad) b O_big O_big (fderiv ℝ P_ker) M_dP := by
        have h := hDFJ.change_width (k := (s + 1) + Q_quad) (v := b) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
        simpa only [div_self b.property.ne', max_self, one_pow, one_mul] using h
      have hP1 := spatial_fderiv_forcingJet_unit_eval (s := s + 1) opObig opΩu hMaps hPFJ.smooth hDFJ' w'
      have hVec := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] S))
        ContinuousLinearMap.norm_id_le hP1 (hInclUnit a)
      have hReal := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
        ContinuousLinearMap.norm_id_le (hMixXiJet i) hVec
      let L_ic : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
      have hLic : ‖L_ic‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [L_ic]
      have hC := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_ic hReal)
        ((mul_le_mul_of_nonneg_right hLic (by positivity)).trans_eq (one_mul _))
      exact JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
        (ContinuousLinearMap.opNorm_lsmul_le) (hBkProdJet (s + 2) w' word) hC
    have hSum := jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun w' _ => hRawTerm w'
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hSum (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]))) ?_
    intro q hq
    let p := (c₀ + (b : ℝ) • q.1, q.2)
    have hSym := (hHsym q hq).1; have hPos := (hHsym q hq).2
    have hGerm : (fun y : E n => (Complex.I • car p y) a i) =ᶠ[𝓝 p.1]
        (fun y : E n => Complex.I * ((mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
          (P_ker y (graph.inclusion p.1 (basis a))) : ℝ) : ℂ)) := by
      filter_upwards [opObig.mem_nhds (hMaps hq)] with y hy
      change Complex.I * ((mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
        («D».kernelPart y (graph.inclusion p.1 (basis a))) : ℝ) : ℂ) = _
      rw [hKerEq y hy]
    have hPull := nativeSource_iteratedFDeriv_eq (H p) hSym hPos (m := s + 2)
      (q := fun y => (Complex.I • car p y) a i)
      (by
        refine ContDiffAt.congr_of_eventuallyEq ?_ hGerm
        let L_all : (S →L[ℝ] S) →L[ℝ] ℂ :=
          Complex.I • (Complex.ofRealCLM.comp ((mixedStressCovector «D».stress (ξ p)
            (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (graph.inclusion p.1 (basis a)))))
        exact (L_all.contDiff.comp_contDiffOn hPFJ.smooth).contDiffAt (opObig.mem_nhds (hMaps hq)))
      word
    change _ = (b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 2)
      (nativeSource (H p) (fun y => fun (_ _ : Unit) => (Complex.I • car p y) a i) · () ())
      (nativeForwardPoint (H p) p.1) (fun l => e₀ (word l))
    rw [hPull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [smul_comm]
    congr 1
    rw [(hGerm.iteratedFDeriv ℝ (s + 2)).eq_of_nhds]
    let L_all : (S →L[ℝ] S) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp ((mixedStressCovector «D».stress (ξ p)
        (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (graph.inclusion p.1 (basis a)))))
    have hLcomp := L_all.iteratedFDeriv_comp_left ((hPFJ.smooth.contDiffAt (opObig.mem_nhds (hMaps hq))).of_le (by simp))
      (i := s + 2) le_rfl
    change L_all ((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 2) P_ker p.1 (fun l => e₀ (w' l))) =
      (b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 2) (L_all ∘ P_ker) p.1 (fun l => e₀ (w' l))
    rw [hLcomp, map_smul]; rfl
  -- Similarly `hEvalDir0` (for `dir p i p.1` and `nativeDirections H dir` at `W z`), `hEvalDir`, `hEvalCon`, `hDrift`
  have hDir0Raw (r a i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a i) M_dir0 := by
    have hPFJ0 : ForcingJet (0 + Q_quad) b O_big O_big P_ker M_P := by
      have h := hPFJ.change_width (k := 0 + Q_quad) (v := b) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
      simpa only [div_self b.property.ne', max_self, one_pow, one_mul] using h
    have hP0 := spatial_forcingJet_unit_eval opObig opΩu hMaps (kOrd := 0) hPFJ0 Fin.elim0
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
      have h2 (u : Fin n) : ‖InnerProductSpace.toDual ℝ (E n) (e₀ u)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; simp [e₀]
      rw [h2 r, h2 i, mul_one, mul_one] at h1
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 (K.le_opNorm v) (norm_nonneg _) hCmix0)).trans_eq (by ring)
    have hLP := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_r hP0) (mul_le_mul_of_nonneg_right hLrNorm hMP)
    have hApp := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] ℂ))
      ContinuousLinearMap.norm_id_le hLP (hInclUnit a)
    refine jetBudget_congr opΩu Subset.rfl hApp fun q hq => ?_
    simp only [pow_zero, one_smul, iteratedFDeriv_zero_apply, ContinuousLinearMap.id_apply, L_r,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rw [← hKerEq _ (hMaps hq)]; rfl
  have hDir1Jet (l a i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
          (dir (c₀ + (b : ℝ) • q.1, q.2)) l (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) a i) M_dir1 := by
    have hTerm (r : Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => (nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) l r : ℝ) •
            dir (c₀ + (b : ℝ) • q.1, q.2) r (c₀ + (b : ℝ) • q.1) a i) (K2 * B_rt * M_dir0) :=
      JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le (hRtJet l r) (hDir0Raw r a i)
    have hSum := jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun r _ => hTerm r
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hSum (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_dir1]))) ?_
    intro q hq
    simp only [nativeDirections, directionChange, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, nativeBackPoint_forward (H _) (hHsym q hq).1 (hHsym q hq).2]
  have hDriftJet (l a i : Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang =>
          drift (spatialEntries (nativeSource (H (c₀ + (b : ℝ) • q.1, q.2)) (car (c₀ + (b : ℝ) • q.1, q.2)))
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)))
            (fun r => nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2)) (dir (c₀ + (b : ℝ) • q.1, q.2)) r
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)))
            (whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2))) l a i) M_drift := by
    -- Part 1: `spatialEntries (nativeSource H car) (W z) l a i`
    have hSpTerm (r : Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) r l •
            ((mixedStressCovector «D».stress (ξ (c₀ + (b : ℝ) • q.1, q.2)) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
              ((iteratedFDeriv ℝ 1 P_ker (c₀ + (b : ℝ) • q.1) (fun _ => e₀ r))
                (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ)) (K2 * B_bk * M_car1) := by
      have hDFJ0 : ForcingJet (0 + Q_quad) b O_big O_big (fderiv ℝ P_ker) M_dP := by
        have h := hDFJ.change_width (k := 0 + Q_quad) (v := b) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
        simpa only [div_self b.property.ne', max_self, one_pow, one_mul] using h
      have hP1 := spatial_fderiv_forcingJet_unit_eval (s := 0) opObig opΩu hMaps hPFJ.smooth hDFJ0 (fun _ => r)
      simp only [pow_zero, one_smul] at hP1
      have hVec := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] S))
        ContinuousLinearMap.norm_id_le hP1 (hInclUnit a)
      have hReal := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
        ContinuousLinearMap.norm_id_le (hMixXiJet i) hVec
      have hC := jetBudget_increase (jetBudget_clm opΩu Subset.rfl Complex.ofRealCLM hReal)
        ((mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Complex.norm_real])
          hReal.2.1).trans_eq (one_mul _))
      exact JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le (hBkJet r l) hC
    have hSp := jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun r _ => hSpTerm r
    have hSpC : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => spatialEntries (nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
            (car (c₀ + (b : ℝ) • q.1, q.2)))
          (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) l a i)
        ((n : ℝ) * (K2 * B_bk * M_car1)) := by
      refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hSp (le_of_eq (by simp [nsmul_eq_mul]))) ?_
      intro q hq
      let p := (c₀ + (b : ℝ) • q.1, q.2)
      have hGerm : (fun y : E n => car p y a i) =ᶠ[𝓝 p.1]
          (fun y : E n => ((mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (P_ker y (graph.inclusion p.1 (basis a))) : ℝ) : ℂ)) := by
        filter_upwards [opObig.mem_nhds (hMaps hq)] with y hy
        change ((mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
          («D».kernelPart y (graph.inclusion p.1 (basis a))) : ℝ) : ℂ) = _
        rw [hKerEq y hy]
      let L_all : (S →L[ℝ] S) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((mixedStressCovector «D».stress (ξ p)
          (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (graph.inclusion p.1 (basis a))))
      have hAt : ContDiffAt ℝ ∞ (fun y : E n => car p y a i) p.1 :=
        ((L_all.contDiff.comp_contDiffOn hPFJ.smooth).contDiffAt (opObig.mem_nhds (hMaps hq)))
          |>.congr_of_eventuallyEq hGerm
      have hPull := nativeSource_iteratedFDeriv_eq (H p) (hHsym q hq).1 (hHsym q hq).2 (m := 1) hAt (fun _ => l)
      have hF1 : fderiv ℝ (fun x => nativeSource (H p) (fun y _ _ => car p y a i) x () ())
          (nativeForwardPoint (H p) p.1) (e₀ l) =
          iteratedFDeriv ℝ 1 (fun x => nativeSource (H p) (fun y _ _ => car p y a i) x () ())
            (nativeForwardPoint (H p) p.1) (fun _ => e₀ l) :=
        (iteratedFDeriv_one_apply (𝕜 := ℝ) (fun _ => e₀ l)).symm
      change ∑ r : Fin n, nativeBack (H p) r l •
          ((mixedStressCovector «D».stress (ξ p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            ((iteratedFDeriv ℝ 1 P_ker p.1 (fun _ => e₀ r)) (graph.inclusion p.1 (basis a))) : ℝ) : ℂ) =
        fderiv ℝ (fun x => nativeSource (H p) (fun y _ _ => car p y a i) x () ())
          (nativeForwardPoint (H p) p.1) (e₀ l)
      rw [hF1, hPull]
      let eFin1 : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
      rw [← Equiv.sum_comp eFin1.symm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [eFin1, Equiv.funUnique_symm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      congr 1
      rw [(hGerm.iteratedFDeriv ℝ 1).eq_of_nhds]
      have hC := L_all.iteratedFDeriv_comp_left ((hPFJ.smooth.contDiffAt (opObig.mem_nhds (hMaps hq))).of_le (by simp)) (i := 1) le_rfl
      change L_all (iteratedFDeriv ℝ 1 P_ker p.1 (fun _ => e₀ r)) = iteratedFDeriv ℝ 1 (L_all ∘ P_ker) p.1 (fun _ => e₀ r)
      rw [hC]; rfl
    -- Part 2: `∑ t, whitenedHessian H t l * dir1 t a i`
    have hHdir := jetBudget_sum opΩu Subset.rfl Finset.univ
      (fun t q => whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) t l *
        nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2)) (dir (c₀ + (b : ℝ) • q.1, q.2)) t
          (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) a i)
      (fun _ => K2 * M_wh * M_dir1)
      (fun t _ => JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hWhEntryJet t l) (hDir1Jet t a i))
    have hHdir' : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q => ∑ t : Fin n, whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) t l *
          nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2)) (dir (c₀ + (b : ℝ) • q.1, q.2)) t
            (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) a i)
        ((n : ℝ) * (K2 * M_wh * M_dir1)) :=
      jetBudget_increase hHdir (le_of_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have hAdd := jetBudget_add opΩu Subset.rfl hSpC hHdir'
    refine jetBudget_congr opΩu Subset.rfl hAdd fun q _ => ?_
    simp [drift, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  -- Higher-order `dir` and `con` word evaluations
  have hEvalDir (s : ℕ) (hs : s ≤ S_ord) (r a i : Fin n) (word : Fin (s + 1) → Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => (b : ℝ) ^ (s + 1) •
          iteratedFDeriv ℝ (s + 1) (fun y => nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
              (dir (c₀ + (b : ℝ) • q.1, q.2)) r y a i)
            (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1))
            (fun l => e₀ (word l)))
        ((n : ℝ) ^ (s + 1) * (K2 * (K2 * B_bk) ^ (s + 1) * ((n : ℝ) * (K2 * B_rt * (K2 * (C_mix * M_P) * M_incl))))) := by
    have hRawTerm (w' : Fin (s + 1) → Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => (∏ l : Fin (s + 1), nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l) (word l)) •
            ∑ u : Fin n, nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r u •
              ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
                (InnerProductSpace.toDual ℝ (E n) (e₀ i))
                (((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1) P_ker (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)))
                  (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ))
          (K2 * (K2 * B_bk) ^ (s + 1) * ((n : ℝ) * (K2 * B_rt * (K2 * (C_mix * M_P) * M_incl)))) := by
      have hInner (u : Fin n) :
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang => nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r u •
              ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
                (InnerProductSpace.toDual ℝ (E n) (e₀ i))
                (((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1) P_ker (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)))
                  (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ))
            (K2 * B_rt * (K2 * (C_mix * M_P) * M_incl)) := by
        have hPFJs : ForcingJet ((s + 1) + Q_quad) b O_big O_big P_ker M_P := by
          have h := hPFJ.change_width (k := (s + 1) + Q_quad) (v := b) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
          simpa only [div_self b.property.ne', max_self, one_pow, one_mul] using h
        have hP1 := spatial_forcingJet_unit_eval opObig opΩu hMaps (kOrd := s + 1) hPFJs w'
        let L_u : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] ℂ) :=
          ContinuousLinearMap.compL ℝ S S ℂ
            (Complex.ofRealCLM.comp (mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
              (InnerProductSpace.toDual ℝ (E n) (e₀ i))))
        have hLuNorm : ‖L_u‖ ≤ C_mix := ContinuousLinearMap.opNorm_le_bound _ hCmix0 fun K => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
            (InnerProductSpace.toDual ℝ (E n) (e₀ i)) (K v) : ℝ) : ℂ)‖ ≤ _
          rw [Complex.norm_real, hDj]
          have h1 := room_mixedStressCovector_norm_le j (InnerProductSpace.toDual ℝ (E n) (e₀ u))
            (InnerProductSpace.toDual ℝ (E n) (e₀ i))
          have h2 (t : Fin n) : ‖InnerProductSpace.toDual ℝ (E n) (e₀ t)‖ = 1 := by
            rw [LinearIsometryEquiv.norm_map]; simp [e₀]
          rw [h2 u, h2 i, mul_one, mul_one] at h1
          exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 (K.le_opNorm v) (norm_nonneg _) hCmix0)).trans_eq (by ring)
        have hLP := jetBudget_increase (jetBudget_clm opΩu Subset.rfl L_u hP1) (mul_le_mul_of_nonneg_right hLuNorm hMP)
        have hVal := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (S →L[ℝ] ℂ))
          ContinuousLinearMap.norm_id_le hLP (hInclUnit a)
        exact JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
          ContinuousLinearMap.opNorm_lsmul_le (hRtJet r u) hVal
      have hSumU : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q => ∑ u : Fin n, nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2)) r u •
            ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
              (InnerProductSpace.toDual ℝ (E n) (e₀ i))
              (((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1) P_ker (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)))
                (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))) : ℝ) : ℂ))
          ((n : ℝ) * (K2 * B_rt * (K2 * (C_mix * M_P) * M_incl))) :=
        jetBudget_increase (jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun u _ => hInner u)
          (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      exact JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le (hBkProdJet (s + 1) w' word) hSumU
    have hSum := jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun w' _ => hRawTerm w'
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hSum (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]))) ?_
    intro q hq
    let p := (c₀ + (b : ℝ) • q.1, q.2)
    let L_dir : (S →L[ℝ] S) →L[ℝ] ℂ :=
      ∑ u : Fin n, nativeRoot (H p) r u • (Complex.ofRealCLM.comp
        ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
          (InnerProductSpace.toDual ℝ (E n) (e₀ i))).comp (ContinuousLinearMap.apply ℝ S (graph.inclusion p.1 (basis a)))))
    have hGerm : (fun y : E n => directionChange (nativeRoot (H p)) (fun u => dir p u y) r a i) =ᶠ[𝓝 p.1]
        (L_dir ∘ P_ker) := by
      filter_upwards [opObig.mem_nhds (hMaps hq)] with y hy
      simp only [L_dir, directionChange, dir, physicalKernelSymbol, rows, nativeGraphRows, Function.comp_apply,
        _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, Complex.real_smul, e₀, hKerEq y hy]
    have hAt : ContDiffAt ℝ ∞ (fun y : E n => directionChange (nativeRoot (H p)) (fun u => dir p u y) r a i) p.1 :=
      ((L_dir.contDiff.comp_contDiffOn hPFJ.smooth).contDiffAt (opObig.mem_nhds (hMaps hq)))
        |>.congr_of_eventuallyEq hGerm
    have hPull := nativeSource_iteratedFDeriv_eq (H p) (hHsym q hq).1 (hHsym q hq).2 (m := s + 1) hAt word
    change _ = (b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1)
      (nativeSource (H p) (fun y => fun (_ _ : Unit) => directionChange (nativeRoot (H p)) (fun u => dir p u y) r a i) · () ())
      (nativeForwardPoint (H p) p.1) (fun l => e₀ (word l))
    rw [hPull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [smul_comm]; congr 1
    rw [(hGerm.iteratedFDeriv ℝ (s + 1)).eq_of_nhds]
    have hC := L_dir.iteratedFDeriv_comp_left ((hPFJ.smooth.contDiffAt (opObig.mem_nhds (hMaps hq))).of_le (by simp)) (i := s + 1) le_rfl
    have hLdirApp :
        L_dir ((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1) P_ker p.1 (fun l => e₀ (w' l))) =
        ∑ u : Fin n, nativeRoot (H p) r u •
          ((mixedStressCovector «D».stress (InnerProductSpace.toDual ℝ (E n) (e₀ u))
            (InnerProductSpace.toDual ℝ (E n) (e₀ i))
            (((b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ (s + 1) P_ker p.1 (fun l => e₀ (w' l)))
              (graph.inclusion p.1 (basis a))) : ℝ) : ℂ) := by
      simp only [L_dir, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply]
    rw [← hLdirApp, hC, map_smul]; rfl
  have hChrJet := (hGeoTan b μ hμ hμ1 «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
    O_big O_big opObig Subset.rfl R₀ R_B F₀ E₁ hGeo hHess).2
  have hEvalCon (s : ℕ) (hs : s ≤ S_ord) (a i : Fin n) (word : Fin s → Fin n) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => (b : ℝ) ^ (s + 1) •
          iteratedFDeriv ℝ s (fun y => nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
              (con (c₀ + (b : ℝ) • q.1, q.2)) y a i)
            (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1))
            (fun l => e₀ (word l)))
        ((n : ℝ) ^ s * (K2 * (K2 * B_bk) ^ s * (K2 * ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) * M_incl))) := by
    have hChrI : ForcingJet (S_ord + 2 + Q_quad) b O_big O_big (homogeneousStress «D».stress «G» (fun _ => e₀ i)) C_chr := by
      rw [hDj]; exact (hChrJet (e₀ i)).increase (by rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one])
    have hPairFJ : ForcingJet (S_ord + 2 + Q_quad) b O_big O_big
        (fun y : E n => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y))
        ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) :=
      ForcingJet.bilinear opObig Subset.rfl (ContinuousLinearMap.compL ℝ S S ℝ)
        (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) hChrI hPFJ
    have hRawTerm (w' : Fin s → Fin n) :
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => (∏ l : Fin s, nativeBack (H (c₀ + (b : ℝ) • q.1, q.2)) (w' l) (word l)) •
            Complex.ofRealCLM ((b : ℝ) • ((b : ℝ) ^ s • iteratedFDeriv ℝ s (fun y => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y))
              (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)) (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a)))))
          (K2 * (K2 * B_bk) ^ s * (K2 * ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) * M_incl)) := by
      have hPairFJs : ForcingJet (s + Q_quad) b O_big O_big
          (fun y : E n => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y))
          ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) := by
        have h := hPairFJ.change_width (k := s + Q_quad) (v := b) (U' := O_big) (Z' := O_big) (by omega) Subset.rfl Subset.rfl
        simpa only [div_self b.property.ne', max_self, one_pow, one_mul] using h
      have hD := spatial_forcingJet_unit_eval opObig opΩu hMaps (kOrd := s) hPairFJs w'
      have hApp := JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
        ContinuousLinearMap.norm_id_le hD (hInclUnit a)
      have hSc : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang => (b : ℝ) • ((b : ℝ) ^ s • iteratedFDeriv ℝ s
            (fun y => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (w' l)) (graph.inclusion (c₀ + (b : ℝ) • q.1) (basis a))))
          (K2 * ((2 : ℝ) ^ (S_ord + 2 + Q_quad) * C_chr * M_P) * M_incl) :=
        jetBudget_increase (JetBudget.const_smul opΩu Subset.rfl (b : ℝ) hApp)
          (by rw [abs_of_pos b.property]; exact mul_le_of_le_one_left (by positivity) hb1)
      have hC := jetBudget_increase (jetBudget_clm opΩu Subset.rfl Complex.ofRealCLM hSc)
        ((mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Complex.norm_real])
          hSc.2.1).trans_eq (one_mul _))
      exact JetBudget.bilinear opΩu Subset.rfl (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le (hBkProdJet s w' word) hC
    have hSum := jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun w' _ => hRawTerm w'
    refine jetBudget_congr opΩu Subset.rfl (jetBudget_increase hSum (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]))) ?_
    intro q hq
    let p := (c₀ + (b : ℝ) • q.1, q.2)
    let L_ev : StrongDual ℝ S →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (graph.inclusion p.1 (basis a)))
    have hGerm : (fun y : E n => con p y a i) =ᶠ[𝓝 p.1]
        (L_ev ∘ fun y => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y)) := by
      filter_upwards [opObig.mem_nhds (hMaps hq)] with y hy
      change ((homogeneousStress «D».stress «G» (fun _ => e₀ i) y («D».kernelPart y (graph.inclusion p.1 (basis a))) : ℝ) : ℂ) = _
      rw [hKerEq y hy]; rfl
    have hAt : ContDiffAt ℝ ∞ (fun y : E n => con p y a i) p.1 :=
      ((L_ev.contDiff.comp_contDiffOn hPairFJ.smooth).contDiffAt (opObig.mem_nhds (hMaps hq)))
        |>.congr_of_eventuallyEq hGerm
    have hPull := nativeSource_iteratedFDeriv_eq (H p) (hHsym q hq).1 (hHsym q hq).2 (m := s) hAt word
    change _ = (b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ s
      (nativeSource (H p) (fun y => fun (_ _ : Unit) => con p y a i) · () ())
      (nativeForwardPoint (H p) p.1) (fun l => e₀ (word l))
    rw [hPull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [smul_comm ((b : ℝ) ^ (s + 1))]
    refine congrArg ((∏ l : Fin s, nativeBack (H p) (w' l) (word l)) • ·) ?_
    rw [(hGerm.iteratedFDeriv ℝ s).eq_of_nhds]
    let g_hom : E n → StrongDual ℝ S :=
      fun y => (homogeneousStress «D».stress «G» (fun _ => e₀ i) y).comp (P_ker y)
    have hC := L_ev.iteratedFDeriv_comp_left
      ((hPairFJ.smooth.contDiffAt (opObig.mem_nhds (hMaps hq))).of_le (by simp)) (i := s) le_rfl
    change Complex.ofRealCLM ((b : ℝ) • ((b : ℝ) ^ s • iteratedFDeriv ℝ s g_hom p.1 (fun l => e₀ (w' l)) (graph.inclusion p.1 (basis a)))) =
      (b : ℝ) ^ (s + 1) • iteratedFDeriv ℝ s (L_ev ∘ g_hom) p.1 (fun l => e₀ (w' l))
    rw [hC, pow_succ', ← smul_smul, map_smul, map_smul]; rfl
  -- Helper: `matrixTaylor` cut-space `JetBudget` from word `JetBudget`
  have hTaylorCut {mOrd : ℕ} (c : (Fin mOrd → Fin n) → E n × Ang → ℂ) (M_w : ℝ) (hMw : 0 ≤ M_w)
      (hcJet : ∀ word : Fin mOrd → Fin n, JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (c word) M_w) :
      JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
        (fun q : E n × Ang => polyCutVec mOrd
          (C ((Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ ^ mOrd) *
            (C ((mOrd.factorial : ℂ)⁻¹) * ∑ word : Fin mOrd → Fin n,
              C (c word q) * ∏ l : Fin mOrd, (X (word l) : MvPolynomial (Fin n) ℂ))))
        ((mOrd.factorial : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ ^ mOrd * ((n : ℝ) ^ mOrd * M_w)) := by
    let fac : ℂ := ((Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ ^ mOrd) * (mOrd.factorial : ℂ)⁻¹
    let mon (word : Fin mOrd → Fin n) : CutSpace n mOrd :=
      polyCutVec mOrd (∏ l : Fin mOrd, (X (word l) : MvPolynomial (Fin n) ℂ))
    have hMonNorm (word : Fin mOrd → Fin n) : ‖mon word‖ ≤ 1 := by
      have hP : (∏ l : Fin mOrd, (X (word l) : MvPolynomial (Fin n) ℂ)) =
          monomial (∑ l : Fin mOrd, Finsupp.single (word l) 1) (1 : ℂ) := by
        induction (Finset.univ : Finset (Fin mOrd)) using Finset.induction_on with
        | empty => simp [monomial_zero']
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, monomial_mul, one_mul]
      have hSq : ‖mon word‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        let eTot := ∑ l : Fin mOrd, Finsupp.single (word l) 1
        have hSumE : ∑ i : Fin n, eTot i ≤ mOrd := by
          dsimp only [eTot]
          simp_rw [Finsupp.finset_sum_apply]
          rw [Finset.sum_comm]
          have h1 (l : Fin mOrd) : ∑ i : Fin n, (Finsupp.single (word l) (1 : ℕ)) i = 1 := by
            simp [Finsupp.single_apply]
          simp [h1]
        let e0 : CutExp n mOrd :=
          ⟨fun i => ⟨eTot i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hSumE)⟩, hSumE⟩
        have he0 : cutExpToFinsupp e0 = eTot := by ext i; rfl
        rw [Finset.sum_eq_single e0]
        · simp [mon, hP, he0, eTot, polyCutVec_apply, coeff_monomial]
        · intro e _ hne
          have hne' : (∑ l : Fin mOrd, Finsupp.single (word l) 1) ≠ cutExpToFinsupp e :=
            fun h => hne (cutExpToFinsupp_injective (he0.trans h).symm)
          simp [mon, hP, polyCutVec_apply, coeff_monomial, hne']
        · intro h; exact (h (Finset.mem_univ e0)).elim
      nlinarith [norm_nonneg (mon word)]
    let termL (word : Fin mOrd → Fin n) : ℂ →L[ℝ] CutSpace n mOrd :=
      (ContinuousLinearMap.lsmul ℂ ℂ (E := CutSpace n mOrd)).flip (mon word) |>.restrictScalars ℝ
    have hTermNorm (word : Fin mOrd → Fin n) : ‖termL word‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [one_mul]; change ‖z • mon word‖ ≤ ‖z‖
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg z) (hMonNorm word)
    have hSum := jetBudget_sum opΩu Subset.rfl Finset.univ (fun word q => termL word (c word q)) (fun _ => M_w)
      fun word _ => jetBudget_increase (jetBudget_clm opΩu Subset.rfl (termL word) (hcJet word))
        ((mul_le_mul_of_nonneg_right (hTermNorm word) hMw).trans_eq (one_mul M_w))
    let scL : CutSpace n mOrd →L[ℝ] CutSpace n mOrd :=
      (ContinuousLinearMap.lsmul ℂ ℂ (E := CutSpace n mOrd) fac).restrictScalars ℝ
    have hScNorm : ‖scL‖ ≤ (mOrd.factorial : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ ^ mOrd :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        change ‖fac • v‖ ≤ _
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg v)
        dsimp only [fac]
        rw [norm_mul, norm_pow, norm_inv, norm_inv, Complex.norm_natCast, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_comm]
    have hTot := jetBudget_increase (jetBudget_clm opΩu Subset.rfl scL hSum)
      (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right hScNorm (by positivity))
    refine jetBudget_congr opΩu Subset.rfl hTot fun q _ => ?_
    change fac • (∑ word : Fin mOrd → Fin n, c word q • mon word) = _
    rw [← mul_assoc, ← map_mul, polyCutVec_C_mul, polyCutVec_sum]
    congr 1; refine Finset.sum_congr rfl fun word _ => (polyCutVec_C_mul mOrd _ _).symm
  -- Define `Q_cut k d` explicitly for all `k, d : ℕ`
  let Q_cut (k d : ℕ) (q : E n × Ang) : (Fin n → CutSpace n d) →L[ℝ] (Fin n → CutSpace n (k + d)) :=
    match k with
    | 0 => 0
    | 1 =>
      let p := (c₀ + (b : ℝ) • q.1, q.2)
      (∑ i : Fin n, constMatMulXCLM d i
        (drift (spatialEntries (nativeSource (H p) (car p)) (nativeForwardPoint (H p) p.1))
          (fun r => nativeDirections (H p) (dir p) r (nativeForwardPoint (H p) p.1))
          (whitenedHessian (H p)) i)) +
      (∑ i : Fin n, constMatPderivCLM d i
        (nativeDirections (H p) (dir p) i (nativeForwardPoint (H p) p.1)))
    | s + 2 =>
      let p := (c₀ + (b : ℝ) • q.1, q.2)
      let Hw := WithLp.toLp 2 (fun rc : Fin n × Fin n => whitenedHessian (H p) rc.1 rc.2)
      matPolyApplyCLM (s + 2) d (fun a l => polyCutVec (s + 2)
        (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (fun y => Complex.I • nativeSource (H p) (car p) y)
          (nativeForwardPoint (H p) p.1) (s + 2)) a l)) +
      (∑ i : Fin n,
        ((cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)).comp
          (matPolyApplyCLM (s + 1) (d + 1) (fun a l => polyCutVec (s + 1)
            (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeDirections (H p) (dir p) i)
              (nativeForwardPoint (H p) p.1) (s + 1)) a l)))).comp
          (envelopeCutOp d i Hw)) +
      (cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega)).comp
        (matPolyApplyCLM s d (fun a l => polyCutVec s
          (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeSource (H p) (con p))
            (nativeForwardPoint (H p) p.1) s) a l)))
  refine ⟨Q_cut, fun k hk1 hkS d hd => ?_⟩
  have hEachLe (k' : ℕ) (hk' : k' ≤ S_ord + 2) (d' : ℕ) (hd' : d' ≤ 3 * S_ord) :
      M_each (⟨k', by omega⟩, ⟨d', by omega⟩) ≤ M_Q :=
    (le_max_right 0 _).trans (Finset.single_le_sum (fun _ _ => le_max_left 0 _)
      (Finset.mem_univ ((⟨k', by omega⟩, ⟨d', by omega⟩) : finIdx)))
  rcases k with _ | _ | s
  · omega
  · refine ⟨?_, fun q _ f hf => ?_⟩
    · have hS1 := jetBudget_sum opΩu Subset.rfl Finset.univ
        (fun i q => constMatMulXCLM d i (drift (spatialEntries (nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
            (car (c₀ + (b : ℝ) • q.1, q.2))) (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)))
          (fun r => nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2)) (dir (c₀ + (b : ℝ) • q.1, q.2)) r
            (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)))
          (whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2))) i))
        (fun i => ‖constMatMulXCLM (n := n) d i‖ * ((n : ℝ) ^ 2 * M_drift))
        (fun i _ => jetBudget_clm opΩu Subset.rfl (constMatMulXCLM d i)
          (jetBudget_increase (Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl _ ((n : ℝ) * M_drift) (by positivity)
            fun a => by simpa only [Fintype.card_fin] using
              Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl _ M_drift (by positivity) fun l => hDriftJet i a l)
            (le_of_eq (by simp [Fintype.card_fin, sq, mul_assoc]))))
      have hS2 := jetBudget_sum opΩu Subset.rfl Finset.univ
        (fun i q => constMatPderivCLM d i (nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
          (dir (c₀ + (b : ℝ) • q.1, q.2)) i (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1))))
        (fun i => ‖constMatPderivCLM (n := n) d i‖ * ((n : ℝ) ^ 2 * M_dir1))
        (fun i _ => jetBudget_clm opΩu Subset.rfl (constMatPderivCLM d i)
          (jetBudget_increase (Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl _ ((n : ℝ) * M_dir1) (by positivity)
            fun a => by simpa only [Fintype.card_fin] using
              Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl _ M_dir1 (by positivity) fun l => hDir1Jet i a l)
            (le_of_eq (by simp [Fintype.card_fin, sq, mul_assoc]))))
      have hTot := jetBudget_add opΩu Subset.rfl hS1 hS2
      refine jetBudget_increase hTot ?_
      rw [← Finset.sum_add_distrib]
      exact hEachLe 1 (by omega) d hd
    · let p := (c₀ + (b : ℝ) • q.1, q.2)
      have hDeg1 : RowDegree (1 + d) (Q q 1 f) := by
        intro a
        change ((∑ i : Fin n, (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * X i) •
            polyApply (constMatrix _) f) a +
          (∑ i : Fin n, (C (Real.sqrt (2 * (1 : ℝ)) : ℂ) : MvPolynomial (Fin n) ℂ) •
            polyApply (constMatrix _) (fun l => pderiv i (f l))) a).totalDegree ≤ 1 + d
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [Finset.sum_apply]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
          simp only [Pi.smul_apply, smul_eq_mul, polyApply, Matrix.mulVec, dotProduct, constMatrix]
          refine (totalDegree_mul _ _).trans (Nat.add_le_add
            ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X i).le))
            ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ =>
              (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hf l))))
        · rw [Finset.sum_apply]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
          simp only [Pi.smul_apply, smul_eq_mul, polyApply, Matrix.mulVec, dotProduct, constMatrix]
          refine (totalDegree_mul _ _).trans (by
            simpa only [totalDegree_C, zero_add] using
              ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ =>
                (totalDegree_mul _ _).trans (by
                  simpa only [totalDegree_C, zero_add] using ((pderiv_totalDegree_le (f l) i).trans (hf l)).trans (by omega)))))
      refine ⟨hDeg1, fun a => ?_⟩
      dsimp only [Q_cut]
      simp only [_root_.add_apply, _root_.sum_apply, Pi.add_apply, Finset.sum_apply]
      change (∑ i : Fin n, constMatMulXCLM d i _ (fun l => polyCutVec d (f l)) a) +
          (∑ i : Fin n, constMatPderivCLM d i _ (fun l => polyCutVec d (f l)) a) =
        polyCutVec (1 + d)
          ((∑ i : Fin n, (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) * X i) •
              polyApply (constMatrix _) f) a +
            (∑ i : Fin n, (C (Real.sqrt (2 * (1 : ℝ)) : ℂ) : MvPolynomial (Fin n) ℂ) •
              polyApply (constMatrix _) (fun l => pderiv i (f l))) a)
      rw [polyCutVec_add, Finset.sum_apply, Finset.sum_apply, polyCutVec_sum, polyCutVec_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hM1 (a' l' : Fin n) : (C (Complex.I * (Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹ *
            drift (spatialEntries (nativeSource (H p) (car p)) (nativeForwardPoint (H p) p.1))
              (fun r => nativeDirections (H p) (dir p) r (nativeForwardPoint (H p) p.1))
              (whitenedHessian (H p)) i a' l') * X i).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X i).le)
        have hEq1 := (matPolyApplyCLM_apply _ hM1 f hf).2 a
        refine hEq1.trans ?_
        congr 1; simp only [Pi.smul_apply, smul_eq_mul, polyApply, Matrix.mulVec, dotProduct, constMatrix, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [constMatPderivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          polyPderivIntoCLM, cutSpaceEquiv_polyCutVec (hf _), Pi.smul_apply, smul_eq_mul, polyApply,
          Matrix.mulVec, dotProduct, constMatrix, Finset.mul_sum, polyCutVec_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← polyCutVec_C_mul]; congr 1; rw [map_mul]; ring
  · have hs : s ≤ S_ord := by omega
    refine ⟨?_, fun q _ f hf => ?_⟩
    · have hJetA : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q => matPolyApplyCLM (s + 2) d (fun a l => polyCutVec (s + 2)
            (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (fun y => Complex.I • nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                (car (c₀ + (b : ℝ) • q.1, q.2)) y)
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (s + 2)) a l)))
          (‖matPolyApplyCLM (n := n) (s + 2) d‖ * ((n : ℝ) ^ 2 * M_polyCar s)) := by
        let fA (a l : Fin n) (q : E n × Ang) : CutSpace n (s + 2) :=
          polyCutVec (s + 2)
            (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (fun y => Complex.I • nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                (car (c₀ + (b : ℝ) • q.1, q.2)) y)
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (s + 2)) a l)
        have hEntryA (a l : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fA a l) (M_polyCar s) := by
          have hT := hTaylorCut (mOrd := s + 2) (fun word q => (b : ℝ) ^ (s + 1) •
              iteratedFDeriv ℝ (s + 2) (fun y => (Complex.I • nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                  (car (c₀ + (b : ℝ) • q.1, q.2)) y) a l)
                (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (fun r => e₀ (word r)))
            _ (by positivity) (fun word => hEvalCar s hs a l word)
          refine jetBudget_congr opΩu Subset.rfl hT fun q _ => ?_
          dsimp only [fA]
          congr 1
          simp only [Matrix.smul_apply, matrixTaylor, entryTaylor, smul_eq_C_mul, Complex.real_smul,
            ← Complex.ofReal_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun word _ => by rw [map_mul]; ring
        have hRowA (a : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q l => fA a l q) ((n : ℝ) * M_polyCar s) := by
          simpa only [Fintype.card_fin] using
            Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fA a) (M_polyCar s) (by positivity) (hEntryA a)
        have hMatA : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q a l => fA a l q) ((n : ℝ) ^ 2 * M_polyCar s) :=
          jetBudget_increase
            (Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fun a q l => fA a l q) ((n : ℝ) * M_polyCar s)
              (by positivity) hRowA)
            (le_of_eq (by simp [Fintype.card_fin, sq, mul_assoc]))
        exact jetBudget_clm opΩu Subset.rfl (matPolyApplyCLM (s + 2) d) hMatA
      have hJetV (i : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q => ((cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)).comp
            (matPolyApplyCLM (s + 1) (d + 1) (fun a l => polyCutVec (s + 1)
              (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
                  (dir (c₀ + (b : ℝ) • q.1, q.2)) i)
                (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (s + 1)) a l)))).comp
            (envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) rc.1 rc.2))))
          (K2 * (‖cutEmbedRowCLM (n := n) (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)‖ *
            (‖matPolyApplyCLM (n := n) (s + 1) (d + 1)‖ * ((n : ℝ) ^ 2 * M_polyDir s))) * M_env d i) := by
        let fV (a l : Fin n) (q : E n × Ang) : CutSpace n (s + 1) :=
          polyCutVec (s + 1)
            (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
                (dir (c₀ + (b : ℝ) • q.1, q.2)) i)
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (s + 1)) a l)
        have hEntryV (a l : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fV a l) (M_polyDir s) := by
          have hT := hTaylorCut (mOrd := s + 1) (fun word q => (b : ℝ) ^ (s + 1) •
              iteratedFDeriv ℝ (s + 1) (fun y => nativeDirections (H (c₀ + (b : ℝ) • q.1, q.2))
                  (dir (c₀ + (b : ℝ) • q.1, q.2)) i y a l)
                (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (fun r => e₀ (word r)))
            _ (by positivity) (fun word => hEvalDir s hs i a l word)
          refine jetBudget_congr opΩu Subset.rfl hT fun q _ => ?_
          dsimp only [fV]
          congr 1
          simp only [Matrix.smul_apply, matrixTaylor, entryTaylor, smul_eq_C_mul, Complex.real_smul,
            ← Complex.ofReal_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun word _ => by rw [map_mul]; ring
        have hRowV (a : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q l => fV a l q) ((n : ℝ) * M_polyDir s) := by
          simpa only [Fintype.card_fin] using
            Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fV a) (M_polyDir s) (by positivity) (hEntryV a)
        have hMatV : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q a l => fV a l q) ((n : ℝ) ^ 2 * M_polyDir s) :=
          jetBudget_increase
            (Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fun a q l => fV a l q) ((n : ℝ) * M_polyDir s)
              (by positivity) hRowV)
            (le_of_eq (by simp [Fintype.card_fin, sq, mul_assoc]))
        have hLeft := jetBudget_clm opΩu Subset.rfl
          (ContinuousLinearMap.compL ℝ (Fin n → CutSpace n (d + 1)) (Fin n → CutSpace n ((s + 1) + (d + 1)))
            (Fin n → CutSpace n ((s + 2) + d)) (cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)))
          (jetBudget_clm opΩu Subset.rfl (matPolyApplyCLM (s + 1) (d + 1)) hMatV)
        have hCompNorm : ‖ContinuousLinearMap.compL ℝ (Fin n → CutSpace n (d + 1)) (Fin n → CutSpace n ((s + 1) + (d + 1)))
            (Fin n → CutSpace n ((s + 2) + d)) (cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega))‖ ≤
            ‖cutEmbedRowCLM (n := n) (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ContinuousLinearMap.opNorm_comp_le _ L
        have hLeft' := jetBudget_increase hLeft (mul_le_mul_of_nonneg_right hCompNorm (by positivity))
        have hEnvJ : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q => envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2)) rc.1 rc.2)))
            (M_env d i) := by
          have h1 := Neon2TransportMenuJets.jetBudget_const Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (envelopeCutOp (n := n) d i 0)
          have h2 := jetBudget_clm opΩu Subset.rfl (envelopePhaseCLM d i) hWhJet
          refine jetBudget_congr opΩu Subset.rfl (jetBudget_add opΩu Subset.rfl h1 h2) fun q _ => ?_
          apply ContinuousLinearMap.ext; intro v; ext a e
          have hZ : polyCutVec 1 (0 : MvPolynomial (Fin n) ℂ) = 0 := by ext e'; simp [polyCutVec]
          simp [envelopeCutOp, envelopePhaseCLM, hZ]
        exact JetBudget.bilinear opΩu Subset.rfl
          (ContinuousLinearMap.compL ℝ (Fin n → CutSpace n d) (Fin n → CutSpace n (d + 1)) (Fin n → CutSpace n ((s + 2) + d)))
          (ContinuousLinearMap.norm_compL_le _ _ _ _) hLeft' hEnvJ
      have hJetG : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q => (cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega)).comp
            (matPolyApplyCLM s d (fun a l => polyCutVec s
              (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                  (con (c₀ + (b : ℝ) • q.1, q.2)))
                (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) s) a l))))
          (‖cutEmbedRowCLM (n := n) (show s + d ≤ (s + 2) + d by omega)‖ *
            (‖matPolyApplyCLM (n := n) s d‖ * ((n : ℝ) ^ 2 * M_polyCon s))) := by
        let fG (a l : Fin n) (q : E n × Ang) : CutSpace n s :=
          polyCutVec s
            (((b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                (con (c₀ + (b : ℝ) • q.1, q.2)))
              (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) s) a l)
        have hEntryG (a l : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fG a l) (M_polyCon s) := by
          have hT := hTaylorCut (mOrd := s) (fun word q => (b : ℝ) ^ (s + 1) •
              iteratedFDeriv ℝ s (fun y => nativeSource (H (c₀ + (b : ℝ) • q.1, q.2))
                  (con (c₀ + (b : ℝ) • q.1, q.2)) y a l)
                (nativeForwardPoint (H (c₀ + (b : ℝ) • q.1, q.2)) (c₀ + (b : ℝ) • q.1)) (fun r => e₀ (word r)))
            _ (by positivity) (fun word => hEvalCon s hs a l word)
          refine jetBudget_congr opΩu Subset.rfl hT fun q _ => ?_
          dsimp only [fG]
          congr 1
          simp only [Matrix.smul_apply, matrixTaylor, entryTaylor, smul_eq_C_mul, Complex.real_smul,
            ← Complex.ofReal_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun word _ => by rw [map_mul]; ring
        have hRowG (a : Fin n) : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q l => fG a l q) ((n : ℝ) * M_polyCon s) := by
          simpa only [Fintype.card_fin] using
            Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fG a) (M_polyCon s) (by positivity) (hEntryG a)
        have hMatG : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q a l => fG a l q) ((n : ℝ) ^ 2 * M_polyCon s) :=
          jetBudget_increase
            (Neon2TransportMenuJets.jetBudget_pi opΩu Subset.rfl (fun a q l => fG a l q) ((n : ℝ) * M_polyCon s)
              (by positivity) hRowG)
            (le_of_eq (by simp [Fintype.card_fin, sq, mul_assoc]))
        have hRaw := jetBudget_clm opΩu Subset.rfl
          (ContinuousLinearMap.compL ℝ (Fin n → CutSpace n d) (Fin n → CutSpace n (s + d))
            (Fin n → CutSpace n ((s + 2) + d)) (cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega)))
          (jetBudget_clm opΩu Subset.rfl (matPolyApplyCLM s d) hMatG)
        have hCompNorm : ‖ContinuousLinearMap.compL ℝ (Fin n → CutSpace n d) (Fin n → CutSpace n (s + d))
            (Fin n → CutSpace n ((s + 2) + d)) (cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega))‖ ≤
            ‖cutEmbedRowCLM (n := n) (show s + d ≤ (s + 2) + d by omega)‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ContinuousLinearMap.opNorm_comp_le _ L
        exact jetBudget_increase hRaw (mul_le_mul_of_nonneg_right hCompNorm (by positivity))
      have hTot := jetBudget_add opΩu Subset.rfl
        (jetBudget_add opΩu Subset.rfl hJetA (jetBudget_sum opΩu Subset.rfl Finset.univ _ _ fun i _ => hJetV i))
        hJetG
      exact jetBudget_increase hTot (hEachLe (s + 2) hkS d hd)
    · -- Action check at `k = s + 2`
      let p := (c₀ + (b : ℝ) • q.1, q.2)
      let A_s := (b : ℂ) ^ (s + 1) • matrixTaylor 1 (fun y => Complex.I • nativeSource (H p) (car p) y)
        (nativeForwardPoint (H p) p.1) (s + 2)
      let V_s (i : Fin n) := (b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeDirections (H p) (dir p) i)
        (nativeForwardPoint (H p) p.1) (s + 1)
      let G_s := (b : ℂ) ^ (s + 1) • matrixTaylor 1 (nativeSource (H p) (con p))
        (nativeForwardPoint (H p) p.1) s
      have hDegA (a l : Fin n) : (A_s a l).totalDegree ≤ s + 2 :=
        (totalDegree_smul_le _ _).trans (matrixTaylor_degree ..)
      have hDegV (i a l : Fin n) : (V_s i a l).totalDegree ≤ s + 1 :=
        (totalDegree_smul_le _ _).trans (matrixTaylor_degree ..)
      have hDegG (a l : Fin n) : (G_s a l).totalDegree ≤ s :=
        (totalDegree_smul_le _ _).trans (matrixTaylor_degree ..)
      have hAppA := matPolyApplyCLM_apply A_s hDegA f hf
      have hAppV (i : Fin n) := matPolyApplyCLM_apply (V_s i) (hDegV i)
        (fun l => envelopeRow 1 (whitenedHessian (H p)) i (f l))
        (fun l => envelopeRow_degree 1 (whitenedHessian (H p)) i (hf l))
      have hAppG := matPolyApplyCLM_apply G_s hDegG f hf
      have hDegTot : RowDegree ((s + 2) + d) (Q q (s + 2) f) := fun a => by
        change (polyApply A_s f a + (∑ i : Fin n, polyApply (V_s i) (fun l => envelopeRow 1 (whitenedHessian (H p)) i (f l))) a +
          polyApply G_s f a).totalDegree ≤ (s + 2) + d
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (hAppA.1 a) ?_))
          ((hAppG.1 a).trans (by omega)))
        rw [Finset.sum_apply]
        exact (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ((hAppV i).1 a).trans (by omega))
      refine ⟨hDegTot, fun a => ?_⟩
      have hCutA : matPolyApplyCLM (s + 2) d (fun a' l' => polyCutVec (s + 2) (A_s a' l'))
          (fun l => polyCutVec d (f l)) a = polyCutVec ((s + 2) + d) (polyApply A_s f a) :=
        hAppA.2 a
      have hCutG : cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega)
          (matPolyApplyCLM s d (fun a' l' => polyCutVec s (G_s a' l'))
            (fun l => polyCutVec d (f l))) a =
          polyCutVec ((s + 2) + d) (polyApply G_s f a) := by
        change cutEmbed (show s + d ≤ (s + 2) + d by omega)
          (matPolyApplyCLM s d (fun a' l' => polyCutVec s (G_s a' l'))
            (fun l => polyCutVec d (f l)) a) = _
        rw [hAppG.2 a, cutEmbed_polyCutVec _ (hAppG.1 a)]
      have hCutV (i : Fin n) : cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)
          (matPolyApplyCLM (s + 1) (d + 1) (fun a' l' => polyCutVec (s + 1) (V_s i a' l'))
            (envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H p) rc.1 rc.2))
              (fun l => polyCutVec d (f l)))) a =
          polyCutVec ((s + 2) + d) (polyApply (V_s i) (fun l => envelopeRow 1 (whitenedHessian (H p)) i (f l)) a) := by
        have hEnvF : envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H p) rc.1 rc.2))
            (fun l => polyCutVec d (f l)) =
            fun l => polyCutVec (d + 1) (envelopeRow 1 (whitenedHessian (H p)) i (f l)) :=
          funext fun l => envelopeCutOp_apply i (whitenedHessian (H p)) f hf l
        change cutEmbed (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)
          (matPolyApplyCLM (s + 1) (d + 1) (fun a' l' => polyCutVec (s + 1) (V_s i a' l'))
            (envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H p) rc.1 rc.2))
              (fun l => polyCutVec d (f l))) a) = _
        rw [hEnvF, (hAppV i).2 a, cutEmbed_polyCutVec _ ((hAppV i).1 a)]
      dsimp only [Q_cut]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        Pi.add_apply, Finset.sum_apply]
      change matPolyApplyCLM (s + 2) d (fun a' l' => polyCutVec (s + 2) (A_s a' l'))
            (fun l => polyCutVec d (f l)) a +
          (∑ i : Fin n, cutEmbedRowCLM (show (s + 1) + (d + 1) ≤ (s + 2) + d by omega)
            (matPolyApplyCLM (s + 1) (d + 1) (fun a' l' => polyCutVec (s + 1) (V_s i a' l'))
              (envelopeCutOp d i (WithLp.toLp 2 (fun rc => whitenedHessian (H p) rc.1 rc.2))
                (fun l => polyCutVec d (f l)))) a) +
          cutEmbedRowCLM (show s + d ≤ (s + 2) + d by omega)
            (matPolyApplyCLM s d (fun a' l' => polyCutVec s (G_s a' l'))
              (fun l => polyCutVec d (f l))) a =
        polyCutVec ((s + 2) + d)
          (polyApply A_s f a +
            (∑ i : Fin n, polyApply (V_s i) (fun l => envelopeRow 1 (whitenedHessian (H p)) i (f l))) a +
            polyApply G_s f a)
      rw [hCutA, hCutG, polyCutVec_add, polyCutVec_add, Finset.sum_apply, polyCutVec_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => hCutV i

end WhitenedOperatorCut

#print axioms exists_room_whitenedOperator_cut_jet_bound

end CriticalEmbedding.Feedback.Neon2MainRoomWhitenedCutJets
