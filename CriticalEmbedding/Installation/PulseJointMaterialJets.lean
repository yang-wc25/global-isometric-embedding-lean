import CriticalEmbedding.Installation.PulseMaterialCost
import CriticalEmbedding.Installation.PulseNativeProfileJets

/-! Joint material/angular jets of the actual weighted vector pulse.
The previous physical radius is used only on the material slots.
The angle is an independent real variable, with no bounded-angle input. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.PulseJointMaterialJets
open PulsePrimitive PulseProfileBudget PulseMaterialHessian

variable {n N m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem fst_bound {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : E→Y) (q : E×ℝ) (i : ℕ) (hf : ContDiffAt ℝ i f q.1) :
    ‖iteratedFDeriv ℝ i (fun t:E×ℝ => f t.1) q‖  ≤  ‖iteratedFDeriv ℝ i f q.1‖ := by
  let L := ContinuousLinearMap.fst ℝ E ℝ
  obtain ⟨T,hT,hh⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨O,hOT,ho,hy⟩ := mem_nhds_iff.mp hT
  have ho' := ho.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right (hh.mono hOT) ho.uniqueDiffOn ho'.uniqueDiffOn
    (show L q ∈ O from hy) (i:=i) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho' (show q∈L ⁻¹' O from hy),
    iteratedFDerivWithin_of_isOpen _ ho (show L q ∈ O from hy)] at eq
  change ‖iteratedFDeriv ℝ i (f ∘ L) q‖  ≤  _
  rw [eq]
  apply ((iteratedFDeriv ℝ i f (L q)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hq : L q = q.1 := rfl
  rw [← hq]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ i f (L q))) (pow_le_one₀ (norm_nonneg L) hL (n:=i)))

private theorem snd_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : E×ℝ)
    (i : ℕ) (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i (Prod.snd : E×ℝ → ℝ) q‖ ≤ 1 := by
  let L := ContinuousLinearMap.snd ℝ E ℝ
  change ‖iteratedFDeriv ℝ i L q‖ ≤ 1
  cases i with
  | zero => omega
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    have d : fderiv ℝ L = fun _=>L := funext (fun _=>L.fderiv)
    rw [d]
    by_cases h : j=0
    · subst j
      simpa only [norm_iteratedFDeriv_zero] using (ContinuousLinearMap.norm_snd_le ℝ E ℝ)
    · rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
      exact zero_le_one

/-- All finite grades of the joint vector primitive in previous material
units follow from the physical tuple (held vector, weights, weighted weak
vectors, amplitude). Only pointwise smoothness on the actual chart is used. -/
theorem exists_joint_material_budget (J : ℕ) (R : ℝ) :
    ∃ H > (0:ℝ), ∀ (p : X → V) (w : Fin m → X → ℝ) (v : Fin m → X → V)
      (a : X → ℝ) (c : X) (r : {t:ℝ // 0<t}) (q : X×ℝ),
      let raw := fun x => (p x,(fun i => w i x),(fun i => w i x • v i x),a x)
      let x := c+(r:ℝ) • q.1
      let K := fun z : X×ℝ => PulseWindowAcceleration.acceleration (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
      ContDiffAt ℝ ∞ raw x →
      (∀ i ≤ J, (r:ℝ)^i * ‖iteratedFDeriv ℝ i raw x‖  ≤  R) →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (jointAtRadius (2*Real.pi) K a c r) q‖ ≤ H := by
  obtain ⟨H,hH,outer⟩ := exists_joint_profile_ceiling V m J R
  let D := max 1 R
  have hd : 1 ≤ D := le_max_left _ _
  have hd0 : 0 ≤ D := zero_le_one.trans hd
  refine ⟨J.factorial*H*D^J,by positivity,?_⟩
  intro p w v a c r q raw x K hraw hb j hj
  let pt := fun z : X => c+(r:ℝ) • z
  let mat := raw ∘ pt
  let input := fun z : X×ℝ => (mat z.1,z.2)
  have reg : ContDiffAt ℝ ∞ mat q.1 := hraw.comp q.1 (contDiffAt_const.add (contDiffAt_id.const_smul _))
  have h1 : ContDiffAt ℝ ∞ (fun z:X×ℝ => mat z.1) q := reg.comp q contDiffAt_fst
  have hinput : ContDiffAt ℝ ∞ input q := h1.prodMk contDiffAt_snd
  have hv : ‖raw x‖  ≤  R := by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le _)
  have hmat (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i mat q.1‖ ≤ R := by
    have he := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling raw c (inv_ne_zero r.property.ne') i q.1
    simp only [inv_inv] at he
    change ‖iteratedFDeriv ℝ i (fun z => raw (c+(r:ℝ) • z)) q.1‖ ≤ R
    rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg r.property.le i)]
    exact hb i (hi.trans hj)
  have hin (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) : ‖iteratedFDeriv ℝ i input q‖ ≤ D^i := by
    have m := (fst_bound mat q i (reg.of_le (by simp))).trans (hmat i hi')
    have t := snd_bound q i hi
    change ‖iteratedFDeriv ℝ i (fun z:X×ℝ => (mat z.1,z.2)) q‖ ≤ D^i
    rw [iteratedFDeriv_prodMk h1 contDiffAt_snd (by simp)]
    apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hd0 _)
    intro u
    rw [ContinuousMultilinearMap.prod_apply,Prod.norm_mk]
    apply max_le
    · exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((m.trans (le_max_right _ _)).trans (le_self_pow₀ hd (by omega))) (by positivity))
    · exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((t.trans hd).trans (le_self_pow₀ hd (by omega))) (by positivity))
  have hc := NativeJointFrameJets.local_comp_bound j (fields : Raw V m × ℝ → V×ℝ) input q H D
    (fields_smooth.contDiffAt.of_le (by simp)) (hinput.of_le (by simp))
    (fun i hi => outer (raw x) hv q.2 i (hi.trans hj)) hin
  let L := ContinuousLinearMap.fst ℝ V ℝ
  have hs : ContDiffAt ℝ ∞ (fields ∘ input) q := fields_smooth.contDiffAt.comp q hinput
  have heq : jointAtRadius (2*Real.pi) K a c r = L ∘ (fields ∘ input) := by
    funext z
    exact (congrArg Prod.fst (fields_actual (p (pt z.1)) (fun i=>w i (pt z.1))
      (fun i=>v i (pt z.1)) (a (pt z.1)) z.2)).symm
  rw [heq,L.iteratedFDeriv_comp_left hs (by simp)]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  apply (mul_le_of_le_one_left (norm_nonneg _) hL).trans
  have fac : (j.factorial:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hj
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right fac hH.le) (pow_le_pow_right₀ hd hj)
    (pow_nonneg hd0 _) (by positivity))

end CriticalEmbedding.Installation.PulseJointMaterialJets
