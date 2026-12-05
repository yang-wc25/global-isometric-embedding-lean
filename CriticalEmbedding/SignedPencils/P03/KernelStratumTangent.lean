import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tangent annihilation on a right-kernel stratum

The fixed manuscript at line 1923 differentiates an actual locally continued
right-kernel vector, then counts the independent covectors which annihilate
the tangent space.  The affine estimate includes the radial direction;
the final lemma removes a genuine one-dimensional radial subspace.
Construction of the smooth rank strata and their projective charts is a
separate geometric step, not asserted by these tangent lemmas.
-/

namespace CriticalEmbedding.SignedPencils.P03

open Filter Topology Module

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Differentiating the actual kernel equation eliminates the derivative of
the kernel section when the stress also annihilates the base direction. -/
theorem bilinear_kernel_tangent (Q : E →L[𝕜] E →L[𝕜] 𝕜)
    {u b : 𝕜 → E} {η b' : E} {t₀ : 𝕜}
    (hu : HasDerivAt u η t₀) (hb : HasDerivAt b b' t₀)
    (hkernel : ∀ᶠ t in 𝓝 t₀, Q (u t) (b t) = 0)
    (hleft : Q (u t₀) = 0) : Q η (b t₀) = 0 := by
  have hprod := Q.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hb)
  have hzero : HasDerivAt (fun t => Q (u t) (b t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : 𝕜)).congr_of_eventuallyEq hkernel
  simpa only [hleft, zero_apply, zero_add] using hprod.unique hzero

/-- The same identity on a genuine multivariable stratum chart. -/
theorem bilinear_kernel_chart_tangent {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] (Q : E →L[𝕜] E →L[𝕜] 𝕜)
    {u b : P → E} {du db : P →L[𝕜] E} {x : P}
    (hu : HasFDerivAt u du x) (hb : HasFDerivAt b db x)
    (hkernel : ∀ᶠ y in 𝓝 x, Q (u y) (b y) = 0)
    (hleft : Q (u x) = 0) (η : P) : Q (du η) (b x) = 0 := by
  have hprod := Q.hasFDerivAt_of_bilinear hu hb
  have hzero : HasFDerivAt (fun y => Q (u y) (b y)) 0 x :=
    (hasFDerivAt_const (𝕜 := 𝕜) (0 : 𝕜) x).congr_of_eventuallyEq hkernel
  have he := congrArg (fun f : P →L[𝕜] 𝕜 => f η) (hprod.unique hzero)
  change Q (u x) (db η) + Q (du η) (b x) = 0 at he
  simpa only [hleft, zero_apply, zero_add] using he

section Dimension

variable [FiniteDimensional 𝕜 E]
variable {W : Type*} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The affine tangent bound in line 1923.  `B` is the actual map taking a
stress to its reading on the continued right-kernel vector. -/
theorem finrank_tangent_le (B : W →ₗ[𝕜] Module.Dual 𝕜 E)
    (T : Submodule 𝕜 E) (t J : ℕ)
    (hW : Module.finrank 𝕜 E - 1 - t ≤ Module.finrank 𝕜 W)
    (hker : Module.finrank 𝕜 B.ker ≤ J)
    (hvanish : ∀ v ∈ T, ∀ q : W, B q v = 0) :
    Module.finrank 𝕜 T ≤ t + J + 1 := by
  have hT : T ≤ B.range.dualCoannihilator := by
    intro v hv
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨q, rfl⟩
    exact hvanish v hv q
  have hmono := Submodule.finrank_mono hT
  have hrank := LinearMap.finrank_range_add_finrank_ker B
  have hann := Subspace.finrank_add_finrank_dualCoannihilator_eq B.range
  omega

/-- After the one-dimensional radial subspace is actually identified, the
projective tangent bound is `t + J`, with no additional dimension loss. -/
theorem finrank_projective_tangent_le (B : W →ₗ[𝕜] Module.Dual 𝕜 E)
    (T : Submodule 𝕜 E) (radial : Submodule 𝕜 T) (t J : ℕ)
    (hW : Module.finrank 𝕜 E - 1 - t ≤ Module.finrank 𝕜 W)
    (hker : Module.finrank 𝕜 B.ker ≤ J)
    (hvanish : ∀ v ∈ T, ∀ q : W, B q v = 0)
    (hradial : Module.finrank 𝕜 radial = 1) :
    Module.finrank 𝕜 (T ⧸ radial) ≤ t + J := by
  have hdim := finrank_tangent_le B T t J hW hker hvanish
  have hquot := Submodule.finrank_quotient_add_finrank radial
  omega

end Dimension
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.bilinear_kernel_tangent
#print axioms CriticalEmbedding.SignedPencils.P03.bilinear_kernel_chart_tangent
#print axioms CriticalEmbedding.SignedPencils.P03.finrank_tangent_le
#print axioms CriticalEmbedding.SignedPencils.P03.finrank_projective_tangent_le
