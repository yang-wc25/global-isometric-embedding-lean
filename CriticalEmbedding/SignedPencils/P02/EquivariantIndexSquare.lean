import CriticalEmbedding.SignedPencils.P02.FredholmTraceSector
import CriticalEmbedding.SignedPencils.P02.TensorIndexTrace
import CriticalEmbedding.SignedPencils.P02.ExteriorParitySum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

/-!
# The equivariant index square in the real pencil obstruction

The two orders of applying the Hardy symbol and the Koszul operator in
TeX 1766–1784 are compared as actual bounded operators. Their compact
difference gives equality of the two index characters. The exterior
character is computed on the actual finite direct sums of exterior powers,
so the factor `2 ^ m` is a conclusion rather than an assumed trace identity.

This module supplies the index argument. Constructing the Hardy operators,
their compact commutator and the Koszul harmonic line is a separate analytic
step; none of those objects is replaced by an axiom or a chosen index value.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open ContinuousLinearMap
open scoped TensorProduct

section IndexSquare

variable {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The integral character at the nonidentity element, expressed using the
actual fixed-sector index and the underlying Fredholm index. -/
def integerIndexCharacter (T : E →L[ℂ] F)
    (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, T (A x) = B (T x)) : ℤ :=
  2 * signIndex T A B h 1 - T.index

theorem integerIndexCharacter_cast (T : E →L[ℂ] F)
    (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, T (A x) = B (T x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ x, B (B x) = x)
    (hT : T.IsFredholm) :
    (integerIndexCharacter T A B h : ℂ) =
      fredholmIndexTrace T A.toLinearMap B.toLinearMap h :=
  (fredholmIndexTrace_eq_fixed_index T A B h ha hb hT).symm

/-- Compactly differing intertwiners have equal characters. Fredholmness
of the second map follows from that of the first, so it is not an input. -/
theorem fredholmIndexTrace_eq_of_compact_sub
    {T U : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hT : T.IsFredholm) (hcompact : IsCompactOperator (U - T))
    (ht : ∀ x, T (A x) = B (T x)) (hu : ∀ x, U (A x) = B (U x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ x, B (B x) = x) :
    fredholmIndexTrace U A.toLinearMap B.toLinearMap hu =
      fredholmIndexTrace T A.toLinearMap B.toLinearMap ht := by
  have hk : ∀ x, (U - T) (A x) = B ((U - T) x) := by
    intro x
    simp only [sub_apply, map_sub, ht, hu]
  have he : T + (U - T) = U := by abel
  simpa only [he] using
    fredholmIndexTrace_add_compact T A B ht ha hb hT (U - T) hcompact hk

/-- The character identity for an equivariant square commuting modulo a
compact operator. All four arrows and all four actions occur in the result. -/
theorem fredholmIndexTrace_compact_square
    (U : E →L[ℂ] F) (V : E →L[ℂ] G)
    (P : F →L[ℂ] H) (Q : G →L[ℂ] H)
    (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (C : G →L[ℂ] G) (D : H →L[ℂ] H)
    (hu : ∀ x, U (A x) = B (U x))
    (hv : ∀ x, V (A x) = C (V x))
    (hp : ∀ x, P (B x) = D (P x))
    (hq : ∀ x, Q (C x) = D (Q x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ x, B (B x) = x)
    (hc : ∀ x, C (C x) = x) (hd : ∀ x, D (D x) = x)
    (hU : U.IsFredholm) (hV : V.IsFredholm)
    (hP : P.IsFredholm) (hQ : Q.IsFredholm)
    (hcompact : IsCompactOperator (P.comp U - Q.comp V)) :
    fredholmIndexTrace P B.toLinearMap D.toLinearMap hp +
        fredholmIndexTrace U A.toLinearMap B.toLinearMap hu =
      fredholmIndexTrace Q C.toLinearMap D.toLinearMap hq +
        fredholmIndexTrace V A.toLinearMap C.toLinearMap hv := by
  have hpu : ∀ x, (P.comp U) (A x) = D ((P.comp U) x) := by
    intro x
    simp only [comp_apply, hu, hp]
  have hqv : ∀ x, (Q.comp V) (A x) = D ((Q.comp V) x) := by
    intro x
    simp only [comp_apply, hv, hq]
  calc
    _ = fredholmIndexTrace (P.comp U) A.toLinearMap D.toLinearMap hpu :=
      (fredholmIndexTrace_comp U A B hu ha hb P D hp hd hU hP).symm
    _ = fredholmIndexTrace (Q.comp V) A.toLinearMap D.toLinearMap hqv :=
      fredholmIndexTrace_eq_of_compact_sub (hQ.comp hV) hcompact hqv hpu ha hd
    _ = _ := fredholmIndexTrace_comp V A C hv ha hc Q D hq hd hV hQ

/-- The same square equality is integral before passing to the complex
character field. No choice of a virtual representation is needed. -/
theorem integerIndexCharacter_compact_square
    (U : E →L[ℂ] F) (V : E →L[ℂ] G)
    (P : F →L[ℂ] H) (Q : G →L[ℂ] H)
    (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (C : G →L[ℂ] G) (D : H →L[ℂ] H)
    (hu : ∀ x, U (A x) = B (U x))
    (hv : ∀ x, V (A x) = C (V x))
    (hp : ∀ x, P (B x) = D (P x))
    (hq : ∀ x, Q (C x) = D (Q x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ x, B (B x) = x)
    (hc : ∀ x, C (C x) = x) (hd : ∀ x, D (D x) = x)
    (hU : U.IsFredholm) (hV : V.IsFredholm)
    (hP : P.IsFredholm) (hQ : Q.IsFredholm)
    (hcompact : IsCompactOperator (P.comp U - Q.comp V)) :
    integerIndexCharacter P B D hp + integerIndexCharacter U A B hu =
      integerIndexCharacter Q C D hq + integerIndexCharacter V A C hv := by
  have he := fredholmIndexTrace_compact_square U V P Q A B C D
    hu hv hp hq ha hb hc hd hU hV hP hQ hcompact
  rw [← integerIndexCharacter_cast P B D hp hb hd hP,
    ← integerIndexCharacter_cast U A B hu ha hb hU,
    ← integerIndexCharacter_cast Q C D hq hc hd hQ,
    ← integerIndexCharacter_cast V A C hv ha hc hV] at he
  exact_mod_cast he

end IndexSquare

section ExteriorCharacter

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The sign involution on the actual `q`th exterior power is scalar. -/
theorem exterior_sign_map (q : ℕ) :
    exteriorPower.map q (-(LinearMap.id : Module.End ℂ V)) =
      (-1 : ℂ) ^ q • (LinearMap.id : Module.End ℂ (⋀[ℂ]^q V)) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.map q (-(LinearMap.id : Module.End ℂ V))
      (exteriorPower.ιMulti ℂ q v) =
    (-1 : ℂ) ^ q • exteriorPower.ιMulti ℂ q v
  rw [exteriorPower.map_apply_ιMulti]
  simpa only [Function.comp_def, LinearMap.neg_apply, LinearMap.id_apply,
    neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (exteriorPower.ιMulti ℂ q).map_smul_univ (fun _ : Fin q => (-1 : ℂ)) v

theorem trace_exterior_sign (q : ℕ) :
    LinearMap.trace ℂ (⋀[ℂ]^q V)
      (exteriorPower.map q (-(LinearMap.id : Module.End ℂ V))) =
      (-1 : ℂ) ^ q * ((Module.finrank ℂ V).choose q : ℂ) := by
  rw [exterior_sign_map, map_smul, LinearMap.trace_id, exteriorPower.finrank_eq,
    smul_eq_mul]

/-- This is the character `(1 - epsilon)^m` evaluated at the involution,
computed on the finite even and odd exterior spaces used by the operator. -/
theorem exterior_even_sub_odd_trace :
    LinearMap.trace ℂ (parityExteriorSpace V true) (parityExteriorAction V true) -
      LinearMap.trace ℂ (parityExteriorSpace V false) (parityExteriorAction V false) =
      (2 : ℂ) ^ Module.finrank ℂ V := by
  classical
  rw [trace_parityExteriorAction, trace_parityExteriorAction]
  unfold exteriorParityTrace
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ q ∈ Finset.range (Module.finrank ℂ V + 1),
        ((Module.finrank ℂ V).choose q : ℂ) := by
      apply Finset.sum_congr rfl
      intro q _
      simp only [trace_exterior_sign]
      by_cases hq : Even q <;> simp [hq, neg_one_pow_eq_ite]
    _ = (2 : ℂ) ^ Module.finrank ℂ V := by
      exact_mod_cast Nat.sum_range_choose (Module.finrank ℂ V)

end ExteriorCharacter

section TensorCharacter

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    (T : E →ₗ[ℂ] F) [FiniteDimensional ℂ T.ker]
    [FiniteDimensional ℂ (F ⧸ T.range)]
    (A : Module.End ℂ E) (B : Module.End ℂ F)
    (h : ∀ x, T (A x) = B (T x))
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The difference of the characters of the two actual tensor operators.
This is the exterior factor in the Fredholm commuting-square calculation. -/
theorem exterior_tensor_index_difference :
    linearIndexTrace (K := ℂ) (E := parityExteriorSpace V true ⊗[ℂ] E)
        (F := parityExteriorSpace V true ⊗[ℂ] F) (T.lTensor (parityExteriorSpace V true))
        (TensorProduct.map (parityExteriorAction V true) A)
        (TensorProduct.map (parityExteriorAction V true) B)
        (fun z : parityExteriorSpace V true ⊗[ℂ] E =>
          tensor_intertwines (K := ℂ) (E := E) (F := F) (Q := parityExteriorSpace V true)
            T (a := A) (b := B) h (parityExteriorAction V true) z) -
      linearIndexTrace (K := ℂ) (E := parityExteriorSpace V false ⊗[ℂ] E)
        (F := parityExteriorSpace V false ⊗[ℂ] F) (T.lTensor (parityExteriorSpace V false))
        (TensorProduct.map (parityExteriorAction V false) A)
        (TensorProduct.map (parityExteriorAction V false) B)
        (fun z : parityExteriorSpace V false ⊗[ℂ] E =>
          tensor_intertwines (K := ℂ) (E := E) (F := F) (Q := parityExteriorSpace V false)
            T (a := A) (b := B) h (parityExteriorAction V false) z) =
      (2 : ℂ) ^ Module.finrank ℂ V * linearIndexTrace T A B h := by
  rw [linearIndexTrace_lTensor (Q := parityExteriorSpace V true) T A B h (parityExteriorAction V true),
    linearIndexTrace_lTensor (Q := parityExteriorSpace V false) T A B h (parityExteriorAction V false),
    ← sub_mul, exterior_even_sub_odd_trace]

end TensorCharacter

end CriticalEmbedding.SignedPencils.P02
