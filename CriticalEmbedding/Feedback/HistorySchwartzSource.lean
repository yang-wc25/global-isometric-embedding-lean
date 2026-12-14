import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Feedback.PurchasedDraw

/-! # A single translated source pays all four readouts

Use the weight of each requested Schwartz seminorm on the true support
of the common vector-valued source. No estimate involving the diameter
of the support enters the conversion. -/

noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {n J : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_source_rectangle (rect : Finset (ℕ × ℕ)) (F : SchwartzMap X V)
    {C : ℝ} (nn : 0 ≤ C)
    (rows : ∀ p ∈ rect, ∀ y ∈ tsupport (F : X → V),
      ‖y‖^p.1 * ‖iteratedFDeriv ℝ p.2 (F : X → V) y‖ ≤ C) :
    (rect.sup (schwartzSeminormFamily ℝ X V)) F ≤ C := by
  apply Seminorm.finset_sup_apply_le nn
  rintro ⟨k,l⟩ hi
  apply SchwartzMap.seminorm_le_bound ℝ k l F nn
  intro y
  by_cases hy : y ∈ tsupport (F : X → V)
  · exact rows (k,l) hi y hy
  · have off : (F : X → V) =ᶠ[𝓝 y] (fun _ : X => (0:V)) := notMem_tsupport_iff_eventuallyEq.mp hy
    rw [(off.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nn
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:V),Pi.zero_apply,norm_zero,mul_zero]
      exact nn

#print axioms history_source_rectangle

private theorem history_output_jet (T : V →L[ℝ] W) (F : SchwartzMap X V)
    (k l : ℕ) (y : X) :
    ‖y‖^k * ‖iteratedFDeriv ℝ l ((SchwartzMap.postcompCLM T F) : X → W) y‖ ≤
      ‖T‖ * SchwartzMap.seminorm ℝ k l F := by
  change ‖y‖^k * ‖iteratedFDeriv ℝ l (T ∘ (F : X → V)) y‖ ≤ _
  rw [T.iteratedFDeriv_comp_left (f := (F : X → V)) (x := y) (F.contDiffAt ⊤)
    (by simp : (l : ℕ∞ω) ≤ ∞)]
  calc
    _ ≤ ‖y‖^k * (‖T‖ * ‖iteratedFDeriv ℝ l F y‖) :=
      mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖T‖ * (‖y‖^k * ‖iteratedFDeriv ℝ l F y‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k l F y) (norm_nonneg _)

theorem history_section_rectangle (rect : Finset (ℕ × ℕ)) (F : SchwartzMap X V)
    {C : ℝ} (paid : (rect.sup (schwartzSeminormFamily ℝ X V)) F ≤ C)
    (T : V →L[ℝ] W) :
    (rect.sup (schwartzSeminormFamily ℝ X W)) (SchwartzMap.postcompCLM T F) ≤ ‖T‖ * C := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) ((apply_nonneg _ _).trans paid))
  rintro ⟨k,l⟩ hi
  have point : SchwartzMap.seminorm ℝ k l F ≤ C :=
    (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ X V) (x:=F) hi).trans paid
  apply SchwartzMap.seminorm_le_bound ℝ k l _ (mul_nonneg (norm_nonneg _) ((apply_nonneg _ _).trans paid))
  exact fun y => (history_output_jet T F k l y).trans (mul_le_mul_of_nonneg_left point (norm_nonneg _))

theorem history_test_rectangle (rect : Finset (ℕ × ℕ)) (F : SchwartzMap X V)
    {C : ℝ} (paid : (rect.sup (schwartzSeminormFamily ℝ X V)) F ≤ C)
    (T : V →L[ℝ] ℂ) :
    (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM T F) ≤ ‖T‖ * C := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) ((apply_nonneg _ _).trans paid))
  rintro ⟨k,l⟩ hi
  have point : SchwartzMap.seminorm ℝ k l F ≤ C :=
    (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ X V) (x:=F) hi).trans paid
  apply SchwartzMap.seminorm_le_bound ℂ k l _ (mul_nonneg (norm_nonneg _) ((apply_nonneg _ _).trans paid))
  exact fun y => (history_output_jet T F k l y).trans (mul_le_mul_of_nonneg_left point (norm_nonneg _))

#print axioms history_section_rectangle
#print axioms history_test_rectangle

/-- Two fixed evaluation costs and the real and imaginary components of
the same profile. The operator norm factors remain explicit, so no
lower bound on the norm of a test is required. -/
theorem history_source_readings (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) {C : ℝ}
    (paid : (rect.sup (schwartzSeminormFamily ℝ X (V →L[ℝ] ℂ))) F ≤ C)
    {R : ℝ} (one : 1 ≤ R) (size : ∀ i, ‖tests i‖ ≤ R) :
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    let test := fun j => (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F)
    let part := fun (T : (V →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ V) =>
      (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM T F)
    0 ≤ R*C ∧ (∀ j, test j ≤ ‖evaluate j‖*(R*C)) ∧
    part re ≤ ‖re‖*(R*C) ∧ part im ≤ ‖im‖*(R*C) ∧
    (∀ j, test j ≤ R*C) ∧ part re ≤ R*C ∧ part im ≤ R*C := by
  intro evaluate re im test part
  have nn : 0 ≤ C := (apply_nonneg _ _).trans paid
  have inc : C ≤ R*C := le_mul_of_one_le_left nn one
  have ev (j : Fin 2) : ‖evaluate j‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans one)
    intro f
    exact (f.le_opNorm (tests j)).trans
      ((mul_le_mul_of_nonneg_left (size j) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have rn : ‖re‖ ≤ R := by
    apply le_trans _ one
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(f x).re‖ ≤ ‖f‖*‖x‖
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (f.le_opNorm _)
  have sn : ‖im‖ ≤ R := by
    apply le_trans _ one
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(f x).im‖ ≤ ‖f‖*‖x‖
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (f.le_opNorm _)
  exact ⟨nn.trans inc,fun j => history_test_rectangle rect F (paid.trans inc) (evaluate j),
    history_section_rectangle rect F (paid.trans inc) re,
    history_section_rectangle rect F (paid.trans inc) im,
    fun j => (history_test_rectangle rect F paid (evaluate j)).trans (mul_le_mul_of_nonneg_right (ev j) nn),
    (history_section_rectangle rect F paid re).trans (mul_le_mul_of_nonneg_right rn nn),
    (history_section_rectangle rect F paid im).trans (mul_le_mul_of_nonneg_right sn nn)⟩

#print axioms history_source_readings

/-- On the final source the actual physical scale cancels all powers
introduced by differentiation of the translated argument. -/
theorem history_terminal_offset (rect : Finset (ℕ × ℕ)) (F : SchwartzMap X V)
    {C : ℝ} (paid : (rect.sup (schwartzSeminormFamily ℝ X V)) F ≤ C)
    (orders : ∀ j ≤ J, (0,j) ∈ rect) (z : X) (d : Pos) (U Z : Set X) :
    ForcingJet J d U Z (fun x => F ((d:ℝ)⁻¹ • (x-z))) C := by
  have nn : 0 ≤ C := (apply_nonneg _ _).trans paid
  have high (j : ℕ) (hj : j ≤ J) (x : X) : ‖iteratedFDeriv ℝ j (F : X → V) x‖ ≤ C := by
    have point : SchwartzMap.seminorm ℝ 0 j F ≤ C :=
      (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ X V) (x:=F) (orders j hj)).trans paid
    exact (by simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 j F x :
      ‖iteratedFDeriv ℝ j (F : X → V) x‖ ≤ SchwartzMap.seminorm ℝ 0 j F).trans point
  simpa only [div_self d.property.ne',max_self,one_pow,one_mul,GaussianPrimary.offset] using
    forcingJet_of_normalized_offset (F : X → V) z d d J U Z F.smooth' C nn
      (fun j hj x _ => high j hj _)

#print axioms history_terminal_offset

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
