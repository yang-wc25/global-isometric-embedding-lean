import CriticalEmbedding.CompactParametrix.ProjectedCokernel
import CriticalEmbedding.SignedPencils.P02.FredholmInvolution
import CriticalEmbedding.SignedPencils.P02.FredholmSignSectors
import Mathlib.Tactic.Module

/-! # Evaluation of the Fredholm index character via the fixed sector

The projected kernel and quotient equivalences identify the fixed
contributions to both dimensions of the Fredholm index. Compact invariance
and composition follow for the actual trace character.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open ContinuousLinearMap

private theorem positiveProjector_fixes {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Module.End ℂ V) (x : V) (hx : a x = x) :
    involutionPositiveProjector a x = x := by
  change (2 : ℂ)⁻¹ • (x + a x) = x
  rw [hx]
  module

private theorem fixed_of_mem_positiveProjector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Module.End ℂ V) (ha : ∀ x, a (a x) = x) {x : V}
    (hx : x ∈ (involutionPositiveProjector a).range) : a x = x := by
  obtain ⟨y,rfl⟩ := hx
  change a ((2 : ℂ)⁻¹ • (y + a y)) = (2 : ℂ)⁻¹ • (y + a y)
  rw [map_smul, map_add, ha, add_comm]

private theorem mem_positiveProjector_of_fixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Module.End ℂ V) {x : V} (hx : a x = x) : x ∈ (involutionPositiveProjector a).range :=
  ⟨x, positiveProjector_fixes a x hx⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, T (A x) = B (T x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ y, B (B y) = y)

private theorem signSector_one_eq_range (A : E →L[ℂ] E) (ha : ∀ x, A (A x) = x) :
    signSector A 1 = (involutionPositiveProjector A.toLinearMap).range := by
  ext x
  rw [mem_signSector, one_smul]
  exact ⟨mem_positiveProjector_of_fixed A.toLinearMap, fixed_of_mem_positiveProjector A.toLinearMap ha⟩

private theorem index_restrict_eq_of_submodule_eq {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y)
    {P P' : Submodule ℂ X} {Q Q' : Submodule ℂ Y} (ep : P = P') (eq : Q = Q')
    (h : ∀ x ∈ P, f x ∈ Q) (h' : ∀ x ∈ P', f x ∈ Q') :
    (f.restrict h).index = (f.restrict h').index := by
  subst P'
  subst Q'
  rfl

include ha hb in
theorem fredholmIndexTrace_eq_fixed_index (hT : T.IsFredholm) :
    fredholmIndexTrace T A.toLinearMap B.toLinearMap h =
      (((2 : ℤ) * signIndex T A B h 1 - T.index : ℤ) : ℂ) := by
  let := hT.finite_ker
  let := hT.finite_coker
  let p := involutionPositiveProjector A.toLinearMap
  let q := involutionPositiveProjector B.toLinearMap
  have hA : A.toLinearMap ^ 2 = 1 := LinearMap.ext ha
  have hB : B.toLinearMap ^ 2 = 1 := LinearMap.ext hb
  have hp := isIdempotent_involutionPositiveProjector A.toLinearMap hA
  have hq := isIdempotent_involutionPositiveProjector B.toLinearMap hB
  have hc : q.comp T.toLinearMap = T.toLinearMap.comp p := by
    ext x
    change (2 : ℂ)⁻¹ • (T x + B (T x)) = T ((2 : ℂ)⁻¹ • (x + A x))
    rw [map_smul, map_add, h]
  have hu : CriticalEmbedding.CompactParametrix.kernelProjection T.toLinearMap p q hc =
      involutionPositiveProjector (kernelAction T A.toLinearMap B.toLinearMap h) := by
    ext x
    rfl
  have hv : CriticalEmbedding.CompactParametrix.quotientProjection T.toLinearMap p q hc =
      involutionPositiveProjector (cokernelAction T A.toLinearMap B.toLinearMap h) := by
    ext y
    change T.range.mkQ ((2 : ℂ)⁻¹ • (y+B y)) =
      (2 : ℂ)⁻¹ • (T.range.mkQ y + T.range.mkQ (B y))
    rw [map_smul, map_add]
  let R := CriticalEmbedding.CompactParametrix.rangeRestriction T.toLinearMap p q hc
  have hi : signIndex T A B h 1 = R.index := index_restrict_eq_of_submodule_eq T.toLinearMap
    (signSector_one_eq_range A ha) (signSector_one_eq_range B hb)
    (fun x hx => (signRestriction T A B h 1 ⟨x,hx⟩).property)
    (fun x hx => (R ⟨x,hx⟩).property)
  have hk := (CriticalEmbedding.CompactParametrix.projectedKernelEquiv T.toLinearMap p q hc hp).finrank_eq
  have hw := (CriticalEmbedding.CompactParametrix.projectedCokernelEquiv T.toLinearMap p q hc hq).finrank_eq
  rw [hu] at hk
  rw [hv] at hw
  unfold fredholmIndexTrace
  rw [trace_involution _ (kernelAction_sq T A.toLinearMap B.toLinearMap h hA),
    trace_involution _ (cokernelAction_sq T A.toLinearMap B.toLinearMap h hB), ← hk, ← hw, hi]
  simp only [R, LinearMap.index_eq_finrank_sub, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

variable [CompleteSpace E] [CompleteSpace F]

include ha hb in
theorem fredholmIndexTrace_add_compact (hT : T.IsFredholm) (K : E →L[ℂ] F)
    (hK : IsCompactOperator K) (hk : ∀ x, K (A x) = B (K x)) :
    fredholmIndexTrace (T + K) A.toLinearMap B.toLinearMap (fun x => by simp [h, hk]) =
      fredholmIndexTrace T A.toLinearMap B.toLinearMap h := by
  rw [fredholmIndexTrace_eq_fixed_index _ _ _ _ ha hb (fredholm_add_compact hT K hK),
    fredholmIndexTrace_eq_fixed_index _ _ _ h ha hb hT,
    signIndex_add_compact hT hK h hk ha hb, index_add_compact hT K hK]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

include ha hb in
theorem fredholmIndexTrace_comp (U : F →L[ℂ] G) (C : G →L[ℂ] G) (hu : ∀ y, U (B y) = C (U y))
    (hc : ∀ z, C (C z) = z) (hT : T.IsFredholm) (hU : U.IsFredholm) :
    fredholmIndexTrace (U.comp T) A.toLinearMap C.toLinearMap (fun x => by simp [h, hu]) =
      fredholmIndexTrace U B.toLinearMap C.toLinearMap hu +
      fredholmIndexTrace T A.toLinearMap B.toLinearMap h := by
  let hcomp : ∀ x, (U.comp T) (A x) = C ((U.comp T) x) := fun x => (congrArg U (h x)).trans (hu (T x))
  change fredholmIndexTrace (U.comp T) A.toLinearMap C.toLinearMap hcomp = _
  rw [fredholmIndexTrace_eq_fixed_index (U.comp T) A C hcomp ha hc (hU.comp hT),
    fredholmIndexTrace_eq_fixed_index _ _ _ hu hb hc hU,
    fredholmIndexTrace_eq_fixed_index _ _ _ h ha hb hT,
    signIndex_comp hT hU h hu ha hb hc, hU.index_comp hT]
  push_cast
  ring

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_eq_fixed_index
#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_add_compact
#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_comp
