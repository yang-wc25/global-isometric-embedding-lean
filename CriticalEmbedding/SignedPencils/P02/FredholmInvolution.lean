import CriticalEmbedding.SignedPencils.P02.AlgebraInvolutionTrace
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-! # The sign character on the actual Fredholm kernel and cokernel -/

namespace CriticalEmbedding.SignedPencils.P02

open ContinuousLinearMap

variable {K E F : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace K E] [NormedSpace K F]
    (T : E →L[K] F) (a : Module.End K E) (b : Module.End K F)
    (hab : ∀ x, T (a x) = b (T x))

/-- The source action preserves the kernel of an intertwiner. -/
def kernelAction : Module.End K T.ker :=
  a.restrict fun x hx => by
    change T (a x) = 0
    rw [hab, show T x = 0 from hx, map_zero]

/-- The target action descends to the actual quotient by the range. -/
def cokernelAction : Module.End K (F ⧸ T.range) :=
  T.range.mapQ T.range b (by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, hab x⟩)

theorem kernelAction_sq (ha : a ^ 2 = 1) : (kernelAction T a b hab) ^ 2 = 1 := by
  ext x
  exact DFunLike.congr_fun ha (x : E)

theorem cokernelAction_sq (hb : b ^ 2 = 1) : (cokernelAction T a b hab) ^ 2 = 1 := by
  ext x
  change Submodule.Quotient.mk (b (b x)) = Submodule.Quotient.mk x
  exact congrArg _ (DFunLike.congr_fun hb x)

/-- The index character at the given involution is evaluated on the genuine
Fredholm kernel and cokernel. -/
noncomputable def fredholmIndexTrace : K :=
  LinearMap.trace K T.ker (kernelAction T a b hab) -
  LinearMap.trace K (F ⧸ T.range) (cokernelAction T a b hab)

variable [CharZero K]

theorem fredholmIndexTrace_isInt (hT : T.IsFredholm) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ∃ z : ℤ, fredholmIndexTrace T a b hab = (z : K) := by
  let := hT.finite_ker
  let := hT.finite_coker
  unfold fredholmIndexTrace
  rw [trace_involution _ (kernelAction_sq T a b hab ha),
      trace_involution _ (cokernelAction_sq T a b hab hb), ← Int.cast_sub]
  exact ⟨_, rfl⟩


/-- Apply the sign-character obstruction to the kernel and cokernel of the
specified operator. The two coordinate representations are projections from
the product of their endomorphism monoids. -/
theorem two_pow_dvd_of_fredholmIndexTrace (hT : T.IsFredholm) (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (m N : ℕ)
    (htrace : (-2 : K) * (N : K) = (2 : K) ^ (m+1) * fredholmIndexTrace T a b hab) :
    2 ^ m ∣ N := by
  let := hT.finite_ker
  let := hT.finite_coker
  let g := (kernelAction T a b hab, cokernelAction T a b hab)
  have hg : g ^ 2 = 1 :=
    Prod.ext (kernelAction_sq T a b hab ha) (cokernelAction_sq T a b hab hb)
  exact two_pow_dvd_of_virtual_trace (MonoidHom.fst _ _) (MonoidHom.snd _ _) g hg m N htrace

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_isInt
#print axioms CriticalEmbedding.SignedPencils.P02.two_pow_dvd_of_fredholmIndexTrace
