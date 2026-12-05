import CriticalEmbedding.SignedPencils.P02.FredholmParametrix
import Mathlib.Tactic.Module

/-! # Restrictions of a Fredholm intertwiner to its sign sectors

Averaging a compact parametrix produces an intertwining parametrix. Its
restrictions give Fredholmness in each sign eigenspace. Ordinary index
composition and perturbation then apply to these actual restrictions.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open ContinuousLinearMap
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G]

def signSector (A : E →L[ℂ] E) (c : ℂ) : Submodule ℂ E :=
  (A - c • ContinuousLinearMap.id ℂ E).ker

@[simp] theorem mem_signSector {A : E →L[ℂ] E} {c : ℂ} {x : E} :
    x ∈ signSector A c ↔ A x = c • x := by
  change A x - c • x = 0 ↔ _
  exact sub_eq_zero

theorem signSector_closed (A : E →L[ℂ] E) (c : ℂ) : IsClosed (signSector A c : Set E) :=
  (A - c • ContinuousLinearMap.id ℂ E).isClosed_ker

private theorem intertwiner_mem_signSector {T : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : ∀ x, T (A x) = B (T x)) (c : ℂ) :
    ∀ x ∈ signSector A c, T x ∈ signSector B c := by
  intro x hx
  rw [mem_signSector, ← h x, mem_signSector.mp hx, map_smul]

def signRestriction (T : E →L[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, T (A x) = B (T x)) (c : ℂ) : signSector A c →L[ℂ] signSector B c :=
  T.restrict (intertwiner_mem_signSector h c)

private def averagedParametrix (S : F →L[ℂ] E) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :=
  (2 : ℂ)⁻¹ • (S + A.comp (S.comp B))

private theorem averagedParametrix_commutes (S : F →L[ℂ] E) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (ha : ∀ x, A (A x) = x) (hb : ∀ y, B (B y) = y) (y : F) :
    averagedParametrix S A B (B y) = A (averagedParametrix S A B y) := by
  simp [averagedParametrix, ha, hb, add_comm]

private theorem averagedParametrix_left {T : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : ∀ x, T (A x) = B (T x)) (ha : ∀ x, A (A x) = x)
    (S : F →L[ℂ] E) (hl : IsCompactOperator (S.comp T - ContinuousLinearMap.id ℂ E)) :
    IsCompactOperator ((averagedParametrix S A B).comp T - ContinuousLinearMap.id ℂ E) := by
  let K := S.comp T - ContinuousLinearMap.id ℂ E
  have hK : IsCompactOperator K := hl
  have he : (averagedParametrix S A B).comp T - ContinuousLinearMap.id ℂ E =
      (2 : ℂ)⁻¹ • (K + A.comp (K.comp A)) := by
    ext x
    simp only [averagedParametrix, K, sub_apply, add_apply, smul_apply, comp_apply,
      id_apply, map_sub, ← h, ha]
    module
  rw [he]
  exact (hK.add ((hK.comp_clm A).clm_comp A)).smul (2 : ℂ)⁻¹

private theorem averagedParametrix_right {T : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : ∀ x, T (A x) = B (T x)) (hb : ∀ y, B (B y) = y)
    (S : F →L[ℂ] E) (hr : IsCompactOperator (T.comp S - ContinuousLinearMap.id ℂ F)) :
    IsCompactOperator (T.comp (averagedParametrix S A B) - ContinuousLinearMap.id ℂ F) := by
  let K := T.comp S - ContinuousLinearMap.id ℂ F
  have hK : IsCompactOperator K := hr
  have he : T.comp (averagedParametrix S A B) - ContinuousLinearMap.id ℂ F =
      (2 : ℂ)⁻¹ • (K + B.comp (K.comp B)) := by
    ext y
    simp only [averagedParametrix, K, sub_apply, add_apply, smul_apply, comp_apply,
      id_apply, map_sub, map_smul, map_add, h, hb]
    module
  rw [he]
  exact (hK.add ((hK.comp_clm B).clm_comp B)).smul (2 : ℂ)⁻¹

variable [CompleteSpace E] [CompleteSpace F]

/-- Every Fredholm intertwiner of involutions is Fredholm on the two actual eigenspaces.
The supplied Fredholm witness need not be equivariant. -/
theorem signRestriction_fredholm {T : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hT : T.IsFredholm) (h : ∀ x, T (A x) = B (T x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ y, B (B y) = y) (c : ℂ) :
    (signRestriction T A B h c).IsFredholm := by
  obtain ⟨S, hl, hr⟩ := (fredholm_iff_exists_compact_parametrix T).mp hT
  exact fredholm_restrict_of_compact_parametrix T (averagedParametrix S A B)
    (averagedParametrix_left h ha S hl) (averagedParametrix_right h hb S hr)
    _ _ (signSector_closed A c) (signSector_closed B c) (intertwiner_mem_signSector h c)
    (intertwiner_mem_signSector (averagedParametrix_commutes S ha hb) c)

/-- The two integer multiplicities of the virtual sign representation are the ordinary
indices on the corresponding eigenspaces. -/
def signIndex (T : E →L[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, T (A x) = B (T x)) (c : ℂ) : ℤ := (signRestriction T A B h c).index

theorem signIndex_add_compact {T K : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hT : T.IsFredholm) (hK : IsCompactOperator K)
    (ht : ∀ x, T (A x) = B (T x)) (hk : ∀ x, K (A x) = B (K x))
    (ha : ∀ x, A (A x) = x) (hb : ∀ y, B (B y) = y) (c : ℂ) :
    signIndex (T+K) A B (fun x => by simp [ht, hk]) c = signIndex T A B ht c := by
  let : CompleteSpace (signSector A c) := (signSector_closed A c).isComplete.completeSpace_coe
  have hc : IsCompactOperator (signRestriction K A B hk c) :=
    compact_restrict K hK _ _ (signSector_closed B c) (intertwiner_mem_signSector hk c)
  have he : signRestriction (T+K) A B (fun x => by simp [ht, hk]) c =
      signRestriction T A B ht c + signRestriction K A B hk c := by
    ext x
    rfl
  unfold signIndex
  rw [he]
  exact index_add_compact (signRestriction_fredholm hT ht ha hb c) (signRestriction K A B hk c) hc

variable [CompleteSpace G]

theorem signIndex_comp {T : E →L[ℂ] F} {U : F →L[ℂ] G}
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} {C : G →L[ℂ] G}
    (hT : T.IsFredholm) (hU : U.IsFredholm)
    (ht : ∀ x, T (A x) = B (T x)) (hu : ∀ y, U (B y) = C (U y))
    (ha : ∀ x, A (A x) = x) (hb : ∀ y, B (B y) = y) (hc : ∀ z, C (C z) = z) (c : ℂ) :
    signIndex (U.comp T) A C (fun x => by simp [ht, hu]) c =
      signIndex T A B ht c + signIndex U B C hu c := by
  have he : signRestriction (U.comp T) A C (fun x => by simp [ht, hu]) c =
      (signRestriction U B C hu c).comp (signRestriction T A B ht c) := rfl
  unfold signIndex
  rw [he, add_comm]
  exact (signRestriction_fredholm hU hu hb hc c).index_comp (signRestriction_fredholm hT ht ha hb c)

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.signRestriction_fredholm
#print axioms CriticalEmbedding.SignedPencils.P02.signIndex_add_compact
#print axioms CriticalEmbedding.SignedPencils.P02.signIndex_comp
