import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! The compatibility quadratic on the elected real right two-plane at
manuscript lines 1945–1952. Its coordinates come from the two real right
vectors, with base point `b = b₁ + i b₂` and tangent direction its conjugate.
The two real tables record respectively `f₂(v)(X₁(w))` and `f₁(v)(X₂(w))`. -/

namespace CriticalEmbedding.SignedPencils.P04

open Complex
open scoped ComplexConjugate

/-- The complex bilinear extension of a real contraction table in a right frame. -/
def rightContraction (M : Fin 2 → Fin 2 → ℝ) (v w : ℂ × ℂ) : ℂ :=
  M 0 0 * v.1 * w.1 + M 0 1 * v.1 * w.2 +
  M 1 0 * v.2 * w.1 + M 1 1 * v.2 * w.2

private def b : ℂ × ℂ := (1, I)
private def bbar : ℂ × ℂ := (1, -I)
private def rootChart (s : ℂ) : ℂ × ℂ := (1 + s, I - s * I)

/-- The actual homogeneous quadratic evaluated at `b+s conj(b)`. -/
def compatibilityChart (P Q : Fin 2 → Fin 2 → ℝ) (s : ℂ) : ℂ :=
  rightContraction P (rootChart s) (rootChart s) -
    rightContraction Q (rootChart s) (rootChart s)

/-- The off-diagonal Hermitian entry in line 1946, with those same indices. -/
noncomputable def hermitianOffDiagonal (P Q : Fin 2 → Fin 2 → ℝ) : ℂ :=
  (rightContraction P b bbar - conj (rightContraction Q b bbar)) / (2 * I)

private theorem realForm_expansion (M : Fin 2 → Fin 2 → ℝ) (s : ℂ) :
    rightContraction M (rootChart s) (rootChart s) =
      rightContraction M b b +
      s * (rightContraction M b bbar + rightContraction M bbar b) +
      s ^ 2 * rightContraction M bbar bbar := by
  simp only [rightContraction, rootChart, b, bbar]
  ring

private theorem realForm_conjugation (M : Fin 2 → Fin 2 → ℝ) :
    rightContraction M bbar b = conj (rightContraction M b bbar) ∧
    rightContraction M bbar bbar = conj (rightContraction M b b) := by
  simp [rightContraction, b, bbar]

private theorem crossCoefficient (u v : ℂ) :
    u + conj u - (v + conj v) = ((-4 * ((u - conj v) / (2 * I)).im : ℝ) : ℂ) := by
  have him : ((u - conj v) / (2 * I)).im = -(u - conj v).re / 2 := by
    rw [mul_comm (2 : ℂ) I, ← div_div, Complex.div_I]
    change (-( (u - conj v) * I) / ((2 : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im, Complex.neg_im, Complex.mul_I_im]
  apply Complex.ext
  · rw [Complex.ofReal_re, him]
    simp only [Complex.add_re, Complex.sub_re, Complex.conj_re]
    ring
  · simp

/-- The chart polynomial has conjugate constant and quadratic coefficients.
Its linear coefficient is the signed fourfold imaginary Hermitian entry. -/
theorem compatibilityChart_expansion (P Q : Fin 2 → Fin 2 → ℝ) (s : ℂ) :
    compatibilityChart P Q s = compatibilityChart P Q 0 +
      s * ((-4 * (hermitianOffDiagonal P Q).im : ℝ) : ℂ) +
      s ^ 2 * conj (compatibilityChart P Q 0) := by
  have iP := realForm_conjugation P
  have iQ := realForm_conjugation Q
  have h0 : compatibilityChart P Q 0 = rightContraction P b b - rightContraction Q b b := by
    simp [compatibilityChart, rootChart, b]
  rw [h0, map_sub]
  unfold compatibilityChart hermitianOffDiagonal
  rw [realForm_expansion, realForm_expansion, iP.1, iP.2, iQ.1, iQ.2, ← crossCoefficient]
  ring

/-- At a compatible mark the affine chart is exactly linear. Its derivative
therefore gives the simple projective root whenever `Im T₁₂ ≠ 0`. -/
theorem compatibility_simple_root (P Q : Fin 2 → Fin 2 → ℝ)
    (hroot : compatibilityChart P Q 0 = 0) (him : (hermitianOffDiagonal P Q).im ≠ 0) :
    HasDerivAt (compatibilityChart P Q) ((-4 * (hermitianOffDiagonal P Q).im : ℝ) : ℂ) 0 ∧
      ((-4 * (hermitianOffDiagonal P Q).im : ℝ) : ℂ) ≠ 0 ∧
      ∀ s : ℂ, compatibilityChart P Q s = 0 ↔ s = 0 := by
  let d : ℂ := ((-4 * (hermitianOffDiagonal P Q).im : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) him)
  have hfun : compatibilityChart P Q = fun s => s * d := by
    funext s
    rw [compatibilityChart_expansion, hroot]
    simp [d]
  rw [hfun]
  refine ⟨?_, hd, ?_⟩
  · simpa [d] using (hasDerivAt_id (0 : ℂ)).mul_const d
  · intro s
    simp [hd]

#print axioms compatibilityChart_expansion
#print axioms compatibility_simple_root

end CriticalEmbedding.SignedPencils.P04
