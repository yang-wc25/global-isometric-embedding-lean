import CriticalEmbedding.Installation.PulseWindowReserve
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The shortest rotation of the held pulse direction

For TeX 2055–2056 we use Mathlib's real rank-one operators and line
reflections. The operator with the displayed skew-square formula equals
the two successive reflections in the held line and in the bisecting
line. This gives a surjective isometry of the whole ambient space.
-/

set_option autoImplicit false
noncomputable section
open InnerProductSpace
open scoped ContDiff

namespace CriticalEmbedding.Installation.PulseRotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ordered outer-product difference (kp^t-pk^t). -/
def skew (p k : V) : V →L[ℝ] V := rankOne ℝ k p - rankOne ℝ p k

/-- The formula in the paper, with its non-antipodal denominator. -/
def rotation (p k : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + skew p k + (1+inner ℝ p k)⁻¹ • (skew p k).comp (skew p k)

/-- Reflect first in the held line, then in the line of the sum. -/
def lineRotation (p k : V) : V ≃ₗᵢ[ℝ] V :=
  (ℝ ∙ p).reflection.trans (ℝ ∙ (p+k)).reflection

theorem denominator_pos (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1) (ha : k ≠ -p) :
    0 < 1+inner ℝ p k := by
  have hn : p+k ≠ 0 := by
    intro h
    apply ha
    calc k = -p+(p+k) := by abel
         _ = -p := by rw [h,add_zero]
  have hs := norm_add_sq_real p k
  rw [hp,hk] at hs
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]

private theorem skew_apply (p k x : V) :
    skew p k x = inner ℝ p x • k - inner ℝ k x • p := by simp [skew]

private theorem reflected_unit (p x : V) (hp : ‖p‖ = 1) :
    (ℝ ∙ p).reflection x = (2*inner ℝ p x) • p-x := by
  rw [Submodule.reflection_singleton_apply]
  change (2 : ℕ) • ((inner ℝ p x / ‖p‖^2) • p) - x = _
  simp only [hp,one_pow,div_one,two_smul]
  module

private theorem reflected_bisector (p k x : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (hq : 1+inner ℝ p k ≠ 0) :
    (1+inner ℝ p k) • (ℝ ∙ (p+k)).reflection x =
      (inner ℝ p x + inner ℝ k x) • (p+k) - (1+inner ℝ p k) • x := by
  have hn : ‖p+k‖^2 = 2*(1+inner ℝ p k) := by
    rw [norm_add_sq_real,hp,hk]; ring
  rw [Submodule.reflection_singleton_apply]
  change (1+inner ℝ p k) • ((2 : ℕ) • ((inner ℝ (p+k) x / ‖p+k‖^2) • (p+k)) - x) = _
  rw [two_smul,← add_smul,smul_sub,smul_smul,hn,inner_add_left]
  congr 2
  field_simp [hq]
  ring

/-- An identity of operators, including their action on every unused
direction. The two factors on the right are actual isometric equivalences. -/
theorem rotation_eq_lineRotation (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (hq : 1+inner ℝ p k ≠ 0) :
    rotation p k = (lineRotation p k).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x
  apply smul_right_injective V hq
  have hpp : inner ℝ p p = 1 := inner_self_eq_one_of_norm_eq_one hp
  have hkk : inner ℝ k k = 1 := inner_self_eq_one_of_norm_eq_one hk
  have hkp : inner ℝ k p = inner ℝ p k := real_inner_comm _ _
  change (1+inner ℝ p k) • (rotation p k x) =
    (1+inner ℝ p k) • (ℝ ∙ (p+k)).reflection ((ℝ ∙ p).reflection x)
  rw [reflected_bisector p k _ hp hk hq,reflected_unit p x hp]
  simp only [rotation,add_apply,ContinuousLinearMap.id_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_add,smul_smul,mul_inv_cancel₀ hq,one_smul,
    skew_apply,inner_sub_right,real_inner_smul_right,hpp,hkk,hkp,mul_one]
  module

theorem rotation_sends_held (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (hq : 1+inner ℝ p k ≠ 0) : rotation p k p = k := by
  rw [rotation_eq_lineRotation p k hp hk hq]
  change (ℝ ∙ (p+k)).reflection ((ℝ ∙ p).reflection p) = k
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self p)]
  apply smul_right_injective V hq
  change (1+inner ℝ p k) • (ℝ ∙ (p+k)).reflection p = (1+inner ℝ p k) • k
  rw [reflected_bisector p k p hp hk hq,inner_self_eq_one_of_norm_eq_one hp,real_inner_comm p k]
  module

/-- Every vector in the target orthogonal complement has a preimage
in the old complement under the same displayed operator. -/
theorem rotation_image_orthogonal (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (hq : 1+inner ℝ p k ≠ 0) :
    (rotation p k) '' ((ℝ ∙ p)ᗮ : Set V) = ((ℝ ∙ k)ᗮ : Set V) := by
  let Q := lineRotation p k
  have hQ (x : V) : rotation p k x = Q x :=
    DFunLike.congr_fun (rotation_eq_lineRotation p k hp hk hq) x
  have hQp : Q p = k := (hQ p).symm.trans (rotation_sends_held p k hp hk hq)
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change rotation p k x ∈ (ℝ ∙ k)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,hQ,← hQp,Q.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := Q.surjective y
    refine ⟨x,?_,hQ x⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    rwa [← hQp,Q.inner_map_map] at hz

/-- The formula fixes the whole common orthogonal complement pointwise. -/
theorem rotation_fixes_common_orthogonal (p k x : V) (hp : inner ℝ p x = 0)
    (hk : inner ℝ k x = 0) : rotation p k x = x := by
  have hD : skew p k x = 0 := by simp [skew_apply,hp,hk]
  simp [rotation,hD]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth operator-valued dependence on the two input fields on the
whole open nonsingular locus. No global unit-field hypotheses are needed. -/
theorem rotation_contDiffAt {p k : X → V} {x : X} {n : ℕ∞ω}
    (hp : ContDiffAt ℝ n p x) (hk : ContDiffAt ℝ n k x) (hq : 1+inner ℝ (p x) (k x) ≠ 0) :
    ContDiffAt ℝ n (fun y => rotation (p y) (k y)) x := by
  have hr (u v : X → V) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
      ContDiffAt ℝ n (fun y => rankOne ℝ (u y) (v y)) x := by
    let B : V →L[ℝ] V →L[ℝ] (V →L[ℝ] V) := rankOne ℝ
    change ContDiffAt ℝ n (fun y => B (u y) (v y)) x
    exact (B.contDiff.contDiffAt.comp x hu).clm_apply hv
  have hD : ContDiffAt ℝ n (fun y => skew (p y) (k y)) x :=
    (hr k p hk hp).sub (hr p k hp hk)
  have hq' := (contDiffAt_const.add (hp.inner ℝ hk)).inv hq
  exact (contDiffAt_const.add hD).add (hq'.smul (hD.clm_comp hD))

#print axioms denominator_pos
#print axioms rotation_eq_lineRotation
#print axioms rotation_sends_held
#print axioms rotation_image_orthogonal
#print axioms rotation_fixes_common_orthogonal
#print axioms rotation_contDiffAt
end CriticalEmbedding.Installation.PulseRotation
