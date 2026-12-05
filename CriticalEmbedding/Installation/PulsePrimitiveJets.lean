import CriticalEmbedding.Installation.CompactIntegralJets
import CriticalEmbedding.Installation.PulseLinearTransport

/-! # Genuine joint jets of the literal pulse primitives

The weighted integral acts on the actual contracted field. Each angular
translation preserves every joint derivative tensor. No norm of an entire
old Hessian replaces the small norm of its contracted row.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulsePrimitiveJets

universe u
variable {X V W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [FiniteDimensional ℝ X] [CompleteSpace W] in
private theorem weighted_integrand_smooth (T : ℝ) (F : X × ℝ → W)
    (O : Set X) (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : (X × ℝ) × ℝ => z.2 • F (z.1.1,T*z.2+z.1.2))
      ((O ×ˢ univ) ×ˢ univ) := by
  have harg : ContDiff ℝ ∞ (fun z : (X × ℝ) × ℝ => (z.1.1,T*z.2+z.1.2)) := by
    fun_prop
  exact contDiff_snd.contDiffOn.smul
    (hF.comp harg.contDiffOn (fun z hz => ⟨hz.1.1,mem_univ _⟩))

/-- Local material smoothness suffices for the genuine joint primitive. -/
theorem periodicPrimitive_joint_contDiffOn (T : ℝ) (hT : T ≠ 0)
    (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : X × ℝ => periodicPrimitive T (fun θ => F (q.1,θ)) q.2)
      (O ×ˢ univ) := by
  have hI := GlobalEmbedding.Paper.contDiffOn_compact_parameter_integral
    (⊤ : ℕ∞) (O ×ˢ univ) (hO.prod isOpen_univ) _ (weighted_integrand_smooth T F O hF)
  have hi : ContDiffOn ℝ ∞
      (fun q : X × ℝ => ∫ t in (0:ℝ)..1, t • F (q.1,T*t+q.2)) (O ×ˢ univ) := by
    simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hI
  simpa only [periodicPrimitive_eq_integral T hT] using hi.const_smul T

/-- Every full joint tensor, including mixed material/angular slots, is
priced by the same tensor of the original field with only the period factor. -/
theorem periodicPrimitive_joint_jet_bound (j : ℕ) (T : ℝ) (hT : T ≠ 0)
    (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ O, ∀ θ : ℝ, ‖iteratedFDeriv ℝ j F (x,θ)‖ ≤ C) :
    ∀ q ∈ O ×ˢ univ,
      ‖iteratedFDeriv ℝ j
        (fun z : X × ℝ => periodicPrimitive T (fun θ => F (z.1,θ)) z.2) q‖ ≤ |T| * C := by
  let G : (X × ℝ) × ℝ → W := fun z => z.2 • F (z.1.1,T*z.2+z.1.2)
  have hG : ContDiffOn ℝ ∞ G ((O ×ˢ univ) ×ˢ univ) := weighted_integrand_smooth T F O hF
  have hslice : ∀ q ∈ O ×ˢ univ, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun y => G (y,t)) q‖ ≤ C := by
    intro q hq t ht
    have hshift : ContDiffAt ℝ j (fun y : X × ℝ => F (y+(0,T*t))) q :=
      ((hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds
        (show q+(0,T*t) ∈ O ×ˢ univ from ⟨by simpa using hq.1,mem_univ _⟩))).comp q
        (contDiff_id.add contDiff_const).contDiffAt).of_le (by simp)
    have he : (fun y => G (y,t)) = (fun y : X × ℝ => t • F (y+(0,T*t))) := by
      funext y
      change t • F (y.1,T*t+y.2) = t • F (y.1+0,y.2+T*t)
      rw [add_zero,add_comm (T*t)]
    rw [he,iteratedFDeriv_const_smul_apply' hshift,norm_smul,
      iteratedFDeriv_comp_add_right j (0,T*t) q,Real.norm_of_nonneg ht.1]
    change t * ‖iteratedFDeriv ℝ j F (q.1+0,q.2+T*t)‖ ≤ C
    rw [add_zero]
    exact ((mul_le_mul_of_nonneg_left (hbound q.1 hq.1 (q.2+T*t)) ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2 hC)).trans_eq (one_mul C)
  have hb := CompactIntegralJets.integral_material_jet_bound j G (O ×ˢ univ)
    (hO.prod isOpen_univ) hG C hslice
  have hI := GlobalEmbedding.Paper.contDiffOn_compact_parameter_integral
    (⊤ : ℕ∞) (O ×ˢ univ) (hO.prod isOpen_univ) G hG
  have hi : ContDiffOn ℝ ∞ (fun q => ∫ t in (0:ℝ)..1, G (q,t)) (O ×ˢ univ) := by
    simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hI
  have he : (fun z : X × ℝ => periodicPrimitive T (fun θ => F (z.1,θ)) z.2) =
      (fun z => T • ∫ t in (0:ℝ)..1, G (z,t)) := by
    funext z
    exact periodicPrimitive_eq_integral T hT _ _
  intro q hq
  rw [he,iteratedFDeriv_const_smul_apply'
    ((hi.contDiffAt ((hO.prod isOpen_univ).mem_nhds hq)).of_le (by simp)),norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb q hq) (abs_nonneg T)

theorem twicePrimitive_joint_jet_bound (j : ℕ) (T : ℝ) (hT : T ≠ 0)
    (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ O, ∀ θ : ℝ, ‖iteratedFDeriv ℝ j F (x,θ)‖ ≤ C) :
    ∀ q ∈ O ×ˢ univ,
      ‖iteratedFDeriv ℝ j
        (fun z : X × ℝ => twicePrimitive T (fun θ => F (z.1,θ)) z.2) q‖ ≤ |T|^2*C := by
  have hfirst := periodicPrimitive_joint_jet_bound j T hT F O hO hF C hC hbound
  have hsecond := periodicPrimitive_joint_jet_bound j T hT
    (fun z : X × ℝ => periodicPrimitive T (fun θ => F (z.1,θ)) z.2) O hO
    (periodicPrimitive_joint_contDiffOn T hT F O hO hF) (|T| * C)
    (mul_nonneg (abs_nonneg T) hC) (fun x hx θ => hfirst (x,θ) ⟨hx,mem_univ θ⟩)
  intro q hq
  exact (hsecond q hq).trans_eq (by ring)

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The actual moving old-row contraction commutes with the literal twice
primitive in a neighborhood. The assumption bounds only its genuine joint
tensor, retaining any small factor already present in that contraction. -/
theorem contracted_twicePrimitive_joint_jet_bound (j : ℕ) (T : ℝ) (hT : T ≠ 0)
    (R : X → V →L[ℝ] W) (K : X × ℝ → V) (O : Set X) (hO : IsOpen O)
    (hR : ContDiffOn ℝ ∞ R O) (hK : ContDiffOn ℝ ∞ K (O ×ˢ univ))
    (hp : ∀ x ∈ O, Function.Periodic (fun θ => K (x,θ)) T)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ O, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ j (fun q : X × ℝ => R q.1 (K q)) (x,θ)‖ ≤ C) :
    ∀ q ∈ O ×ˢ univ,
      ‖iteratedFDeriv ℝ j (fun z : X × ℝ =>
        R z.1 (twicePrimitive T (fun θ => K (z.1,θ)) z.2)) q‖ ≤ |T|^2*C := by
  have hF : ContDiffOn ℝ ∞ (fun q : X × ℝ => R q.1 (K q)) (O ×ˢ univ) :=
    (hR.comp contDiff_fst.contDiffOn (fun q hq => hq.1)).clm_apply hK
  have hb := twicePrimitive_joint_jet_bound j T hT _ O hO hF C hC hbound
  intro q hq
  have he : (fun z : X × ℝ => R z.1 (twicePrimitive T (fun θ => K (z.1,θ)) z.2)) =ᶠ[𝓝 q]
      (fun z => twicePrimitive T (fun θ => R z.1 (K (z.1,θ))) z.2) := by
    apply Filter.eventually_of_mem ((hO.prod isOpen_univ).mem_nhds hq)
    intro z hz
    have hk : Continuous (fun θ : ℝ => K (z.1,θ)) := by
      apply continuousOn_univ.mp
      exact hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hz.1,mem_univ θ⟩)
    exact (PulseLinearTransport.twicePrimitive_clm (R z.1) T hT _ hk (hp z.1 hz.1) z.2).symm
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb q hq

#print axioms periodicPrimitive_joint_contDiffOn
#print axioms periodicPrimitive_joint_jet_bound
#print axioms twicePrimitive_joint_jet_bound
#print axioms contracted_twicePrimitive_joint_jet_bound

end CriticalEmbedding.Installation.PulsePrimitiveJets
