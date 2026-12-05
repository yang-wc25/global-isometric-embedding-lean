import CriticalEmbedding.SignedPencils.P02.FredholmInvolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The character contribution from a fixed one-dimensional harmonic space

TeX 1759–1766 identifies the even harmonic vectors with the constants and
the odd harmonic space with zero. The lemma here converts those two concrete
kernel computations into the identity character of the Fredholm index.
-/

namespace CriticalEmbedding.SignedPencils.P02

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem fredholmIndexTrace_eq_one_of_harmonic_line (T : E →L[ℂ] F) (hT : T.IsFredholm)
    (a : Module.End ℂ E) (b : Module.End ℂ F) (ht : ∀ x, T (a x) = b (T x))
    (v : E) (hv : v ≠ 0) (hfix : a v = v) (hk : T.ker = ℂ ∙ v)
    (hadj : T.adjoint.ker = ⊥) : fredholmIndexTrace T a b ht = 1 := by
  let := hT.finite_ker
  have : CompleteSpace T.range := hT.isClosed_range.isComplete.completeSpace_coe
  have hr : T.range = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (T.orthogonal_range.trans hadj)
  have : Subsingleton (F ⧸ T.range) := Submodule.Quotient.subsingleton_iff.mpr hr
  have hid : kernelAction T a b ht = LinearMap.id := by
    ext x
    have hx : (x : E) ∈ ℂ ∙ v := hk.le x.property
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    change a (x : E) = (x : E)
    rw [← hc, map_smul, hfix]
  have hzero : cokernelAction T a b ht = 0 := Subsingleton.elim _ _
  unfold fredholmIndexTrace
  rw [hid, hzero, map_zero, sub_zero, LinearMap.trace_id, hk, finrank_span_singleton hv]
  simp

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_eq_one_of_harmonic_line
