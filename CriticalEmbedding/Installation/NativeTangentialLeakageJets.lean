import CriticalEmbedding.Installation.NativeTangentialFactor
import CriticalEmbedding.Installation.NativePhysicalRadialJets

/-! Native jets of the actual old raw tangential Hessian in the new
normal space. The old derivative chain is priced at its previous width. -/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.UniformPolar
open CriticalEmbedding.Installation.NativeTangentialFactor CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativeCircleLeakage CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeTangentialLeakageJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V

private local instance hessGroup : NormedAddCommGroup Hess := inferInstance
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

/-- Postcomposition applies an ambient operator after both Hessian slots. -/
def postTensor : (V →L[ℝ] V) →L[ℝ] Hess →L[ℝ] Hess :=
  (ContinuousLinearMap.compL ℝ D (D →L[ℝ] V) (D →L[ℝ] V)).comp (ContinuousLinearMap.compL ℝ D V V)

theorem norm_postTensor_le : ‖postTensor (n:=n) (N:=N)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  intro v
  change ‖A.comp (B v)‖ ≤ ‖A‖*‖B‖*‖v‖
  rw [mul_assoc]
  exact (A.opNorm_comp_le (B v)).trans (mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg A))

def leakage (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (L : ℝ) (x : D) : Hess :=
  let z := c+(s:ℝ) • x
  let Q := nativePosition F c s + (L*(s:ℝ)) • Z
  let A := fderiv ℝ F z
  L⁻¹ • postTensor ((firstJetNormal (fderiv ℝ Q x)).starProjection.comp
    (LinearMap.range A.toLinearMap).starProjection) (fderiv ℝ (fderiv ℝ F) z)

theorem leakage_apply (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (L : ℝ) (x v w : D) :
    leakage F Z c s L x v w = L⁻¹ • (firstJetNormal (fderiv ℝ
      (nativePosition F c s + (L*(s:ℝ)) • Z) x)).starProjection
      (oldTangential F (c+(s:ℝ) • x) v w) := rfl

/-- Rescaling the old data gives a bounded first-jet field and a bounded
rPrev times its entire raw physical Hessian. Both budgets come from the
same old map and only its original j+1 spatial derivative norms. -/
theorem old_physical_budgets (J : ℕ) (F : D → V) (c : D) (s r : {t : ℝ // 0<t})
    (hsr : (s:ℝ) ≤ r) (O Ω : Set D) (hO : IsOpen Ω) (M : ℝ) (hM : 0≤M)
    (hF : ContDiffOn ℝ ∞ F Ω) (hw : ∀ x ∈ O, c+(s:ℝ) • x ∈ Ω)
    (hf : ∀ j ≤ J+1, ∀ x ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (c+(s:ℝ) • x)‖ ≤ M) :
    let point := fun y : D => c+(s:ℝ) • y
    let A := fderiv ℝ F ∘ point
    let H := (r:ℝ) • ((fderiv ℝ (fderiv ℝ F)) ∘ point)
    ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ H O ∧ WeightedJetBound J nativeScale O A M ∧ WeightedJetBound J nativeScale O H M := by
  intro point A H
  have hd := hF.fderiv_of_isOpen hO (m:=∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hO (m:=∞) (by simp)
  have hpt : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have ha := hd.comp hpt.contDiffOn hw
  have hh := hdd.comp hpt.contDiffOn hw
  refine ⟨ha,hh.const_smul (r:ℝ),⟨hM,?_⟩,hM,?_⟩
  · intro j hj x hx
    have he := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling (fderiv ℝ F) c (inv_ne_zero s.property.ne') j x
    simp only [inv_inv] at he
    change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun y => fderiv ℝ F (c+(s:ℝ) • y)) x‖ ≤ M
    rw [one_pow,one_mul,he,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _),norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans (hf j (by omega) x hx)
  · intro j hj x hx
    have he := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling (fderiv ℝ (fderiv ℝ F)) c (inv_ne_zero s.property.ne') j x
    simp only [inv_inv] at he
    have hreg : ContDiffAt ℝ j ((fderiv ℝ (fderiv ℝ F)) ∘ point) x :=
      (((hdd.contDiffAt (hO.mem_nhds (hw x hx))).comp x hpt.contDiffAt).of_le (by simp))
    rw [show H = (r:ℝ) • ((fderiv ℝ (fderiv ℝ F)) ∘ point) from rfl,
      iteratedFDeriv_const_smul_apply hreg,norm_smul,Real.norm_of_nonneg r.property.le]
    change (1:ℝ)^j*((r:ℝ)*‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (fderiv ℝ F) (c+(s:ℝ) • y)) x‖) ≤ M
    rw [one_pow,one_mul,he,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _),
      norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.property.le hsr j) r.property.le) (norm_nonneg _)).trans
    simpa only [pow_succ,mul_comm (r:ℝ) _] using hf (j+1) (by omega) x hx

/-- The entire actual bilinear tensor is controlled before choosing the
slope, widths, physical map, or native displacement. The old Hessian can
grow like the reciprocal previous width. -/
theorem exists_physical_leakage_jets (J : ℕ) (a M : ℝ) (ha : 0<a) (hM : 0≤M) :
    ∃ K > 0, ∀ (L : ℝ), 0<L → ∀ (c : D) (s r : {t : ℝ // 0<t}), (s:ℝ)≤r →
    L*(s:ℝ)≤1 → L*(s:ℝ)*M≤a/2 → ∀ (O Ω : Set D), IsOpen O → IsOpen Ω →
    ∀ (F Z : D → V), ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ Z O →
    (∀ x ∈ O, c+(s:ℝ) • x ∈ Ω) → (∀ x ∈ O, ∀ v, a*‖v‖ ≤ ‖fderiv ℝ F (c+(s:ℝ) • x) v‖) →
    (∀ j ≤ J+1, ∀ x ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (c+(s:ℝ) • x)‖ ≤ M) →
    WeightedJetBound (J+1) nativeScale O Z M →
    JetBudget J nativeScale O O (leakage F Z c s L) (K*((s:ℝ)/r)) := by
  obtain ⟨C,hC,hcoef⟩ := exists_tilt_operator_jets (n:=n) (N:=N) J a M ha hM
  let K := 2^J*C*M+1
  have hk : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hk,?_⟩
  intro L hL c s r hsr hμ hsmall O Ω hO hΩ F Z hF hZ hw hl hj bz
  let μ := L*(s:ℝ)
  let point := fun y : D => c+(s:ℝ) • y
  let A := fderiv ℝ F ∘ point
  let W := fderiv ℝ Z
  let H := (r:ℝ) • ((fderiv ℝ (fderiv ℝ F)) ∘ point)
  let T := fun y => tiltOperator (A y) (W y) μ
  have hW : ContDiffOn ℝ ∞ W O := hZ.fderiv_of_isOpen hO (by simp)
  have bW : WeightedJetBound J nativeScale O W M := by
    refine ⟨hM,?_⟩
    intro j hj x hx
    simpa only [W,norm_iteratedFDeriv_fderiv,one_pow,one_mul] using bz.2 (j+1) (by omega) x hx
  obtain ⟨hA,hH,bA,bH⟩ := old_physical_budgets J F c s r hsr O Ω hΩ M hM hF hw hj
  have bt := hcoef μ (mul_nonneg hL.le s.property.le) hμ hsmall O hO A W hA hW hl bA bW
  have bc := JetBudget.bilinear hO Set.Subset.rfl postTensor norm_postTensor_le bt
    (show JetBudget J nativeScale O O H M from ⟨hH.of_le (by simp),bH⟩)
  let f := (-(s:ℝ)/(r:ℝ)) • (fun y => postTensor (T y) (H y))
  have b := JetBudget.const_smul hO Set.Subset.rfl (-(s:ℝ)/(r:ℝ)) bc
  have eq : Set.EqOn (leakage F Z c s L) f O := by
    intro x hx
    have hFd := (hF.contDiffAt (hΩ.mem_nhds (hw _ hx))).differentiableAt (by simp)
    have hZd := (hZ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hP : DifferentiableAt ℝ (nativePosition F c s) x :=
      ((hFd.comp x ((differentiableAt_id.const_smul (s:ℝ)).const_add c)).sub_const (F c)).const_smul ((s:ℝ)⁻¹)
    have hQ : fderiv ℝ (nativePosition F c s + μ • Z) x = A x + μ • W x := by
      rw [fderiv_add hP (hZd.const_smul _),fderiv_const_smul hZd,nativePosition_fderiv F c s x hFd]
      rfl
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [leakage_apply,hQ]
    change L⁻¹ • (firstJetNormal (A x+μ • W x)).starProjection
      ((LinearMap.range (A x).toLinearMap).starProjection (hessian F (point x) v w)) =
      (-(s:ℝ)/(r:ℝ)) • (T x ((r:ℝ) • hessian F (point x) v w))
    rw [normal_of_old_tangent _ _ _ _ (injective_of_lower (A x) a ha (hl x hx)),map_smul,smul_smul,smul_smul]
    change (L⁻¹ * -μ) • _ = (-(s:ℝ)/(r:ℝ)*(r:ℝ)) • _
    congr 1
    dsimp only [μ]
    field_simp [hL.ne',r.property.ne']
  have hratio : 0≤(s:ℝ)/(r:ℝ) := div_nonneg s.property.le r.property.le
  have bb : JetBudget J nativeScale O O f (K*((s:ℝ)/r)) := b.le (by
    rw [neg_div,abs_neg,abs_of_nonneg hratio,mul_comm ((s:ℝ)/(r:ℝ))]
    dsimp only [K]
    nlinarith)
  refine ⟨bb.1.congr eq,bb.2.1,?_⟩
  intro j hj x hx
  have hnear := eq.eventuallyEq_of_mem (hO.mem_nhds hx)
  rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact bb.2.2 j hj x hx

end CriticalEmbedding.Installation.NativeTangentialLeakageJets
