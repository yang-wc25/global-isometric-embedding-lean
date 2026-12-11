import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Angular derivative of the funded held rows

A held product consists of its old measuring square and all the funded
cosines. The constant slot below retains that square, including its
pulse dependence. Every master slot retains the derivative of its own
character and the slow variation of its amplitude.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Filter Topology
open scoped ContDiff BigOperators Classical

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]

/-- Read the measuring diagonal and all master amplitudes at one
material point. The extra constant slot carries the old square. -/
def registeredHeldWaveBlock (old : X → ℝ) (amp : J → X → ℝ) (x : X) :
    (Option J → ℝ) →L[ℝ] ℝ :=
  old x • ContinuousLinearMap.proj none + ∑ i, amp i x • ContinuousLinearMap.proj (some i)

theorem registeredHeldWaveBlock_apply (old : X → ℝ) (amp : J → X → ℝ) (x : X) (v : Option J → ℝ) :
    registeredHeldWaveBlock old amp x v=old x*v none+∑ j,amp j x*v (some j) := by
  simp [registeredHeldWaveBlock,ContinuousLinearMap.sum_apply,smul_eq_mul]

def registeredHeldWaveDirections (φ : J → X → ℝ) (x : X) (s : ℝ) : Option J → ℝ
  | none => 1
  | some i => -Real.cos (φ i x/s)

def registeredHeldWaveAngularJet (φ : J → X → ℝ) (x : X) (s : ℝ) :
    X →L[ℝ] (Option J → ℝ) :=
  ContinuousLinearMap.pi (fun i => i.elim 0 (fun j => Real.sin (φ j x/s) • fderiv ℝ (φ j) x))

/-- The derivative subtracts the angular part exactly. The remaining
operator differentiates the old square and the amplitudes at fixed
angles. The angular direction has sup norm at most one. -/
theorem registered_held_wave_scale_error (old : X → ℝ) (amp φ : J → X → ℝ)
    (c : X) (s : ℝ) (hs : 0<s) (y : X) (ho : DifferentiableAt ℝ old (c+s • y))
    (ha : ∀ j, DifferentiableAt ℝ (amp j) (c+s • y))
    (hf : ∀ j, DifferentiableAt ℝ (φ j) (c+s • y)) :
    let p := fun t => c+s • t
    let x := p y
    let M := registeredHeldWaveBlock old amp
    let r := fun t => registeredHeldWaveDirections φ (p t) s
    let jet := registeredHeldWaveAngularJet φ x s
    let row := fun t => old (p t)+∑ j, amp j (p t)*(-Real.cos (φ j (p t)/s))
    DifferentiableAt ℝ row y ∧ fderiv ℝ row y-(M x).comp jet=s • (fderiv ℝ M x).flip (r y) ∧
      ‖fderiv ℝ row y-(M x).comp jet‖≤s*‖fderiv ℝ M x‖ := by
  intro p x M r jet row
  let scale := s • ContinuousLinearMap.id ℝ X
  have hp : HasFDerivAt p scale y := (hasFDerivAt_const_add_iff c).2 scale.hasFDerivAt
  let proj (i : Option J) : (Option J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have oldReg : DifferentiableAt ℝ (fun u => old u • proj none) x := ho.smul (differentiableAt_const (proj none))
  have ampReg (i : J) : DifferentiableAt ℝ (fun u => amp i u • proj (some i)) x :=
    (ha i).smul (differentiableAt_const (proj (some i)))
  have hM : DifferentiableAt ℝ M x := oldReg.add (DifferentiableAt.fun_sum fun i _ => ampReg i)
  have hr : HasFDerivAt r jet y := by
    apply hasFDerivAt_pi.mpr
    intro i
    cases i with
    | none => exact hasFDerivAt_const (1:ℝ) y
    | some i =>
      let β := fderiv ℝ (φ i) x
      have cancel : s⁻¹ • β.comp scale=β := by
        apply ContinuousLinearMap.ext
        intro v
        change s⁻¹*β (s • v)=β v
        rw [map_smul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
      have hd : HasFDerivAt (fun t => φ i (p t)/s) β y := by
        have h := ((hf i).hasFDerivAt.comp y hp).const_smul s⁻¹
        rw [cancel] at h
        change HasFDerivAt (fun t => s⁻¹ * φ i (p t)) β y at h
        simpa only [div_eq_mul_inv,mul_comm] using h
      have hc := ((Real.hasDerivAt_cos (φ i x/s)).hasFDerivAt.comp y hd).neg
      convert hc using 1 <;> first
      | rfl
      | apply ContinuousLinearMap.ext
        intro v
        change Real.sin (φ i x/s)*β v= -(β v * -Real.sin (φ i x/s))
        ring
  let model := fun t => M (p t) (r t)
  have same : row=model := by
    funext t
    simp only [model,registeredHeldWaveBlock_apply,M,r,registeredHeldWaveDirections,mul_one,row]
  have j := (hM.hasFDerivAt.comp y hp).clm_apply hr
  have err : fderiv ℝ model y-(M x).comp jet=s • (fderiv ℝ M x).flip (r y) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun j.fderiv v
    change fderiv ℝ model y v=M x (jet v)+fderiv ℝ M x (s • v) (r y) at h
    change fderiv ℝ model y v-M x (jet v)=s*fderiv ℝ M x v (r y)
    rw [h,map_smul,_root_.smul_apply,smul_eq_mul,add_sub_cancel_left]
  have unit : ‖r y‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
    rintro (_ | i)
    · simp [r,registeredHeldWaveDirections]
    · simpa [r,registeredHeldWaveDirections,Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  rw [same]
  refine ⟨j.differentiableAt,err,?_⟩
  rw [err,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine ContinuousLinearMap.opNorm_le_bound ((fderiv ℝ M x).flip (r y)) (norm_nonneg (fderiv ℝ M x)) ?_
  intro v
  calc
    ‖fderiv ℝ M x v (r y)‖ ≤ ‖fderiv ℝ M x v‖*‖r y‖ := (fderiv ℝ M x v).le_opNorm _
    _ ≤ ‖fderiv ℝ M x v‖ := mul_le_of_le_one_right (norm_nonneg _) unit
    _ ≤ ‖fderiv ℝ M x‖*‖v‖ := (fderiv ℝ M x).le_opNorm _

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_held_wave_scale_error
