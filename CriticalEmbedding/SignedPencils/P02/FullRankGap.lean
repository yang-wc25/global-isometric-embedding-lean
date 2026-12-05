import CriticalEmbedding.SignedPencils.P02.ProjectivePencilMap

namespace CriticalEmbedding.SignedPencils.P02

open Metric Module

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On the index-zero gap the pencil sends the entire tautological domain
onto the target. The isomorphism is induced by the actual descended map. -/
theorem fullRankGapEquiv {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (A : V →L[ℝ] (E →L[ℝ] F)) (u : sphere (0 : V) 1)
    (hr : finrank ℝ (A u.val).toLinearMap.range = n) :
    let P := (1 : E →L[ℝ] E)
    let D := (tensorLineProjector u.val P).toLinearMap.range
    ∃ e : D ≃ₗ[ℝ] F, ∀ v, e v = projectivePencilMap A (Quotient.mk _ u) v.val := by
  let P := (1 : E →L[ℝ] E)
  let T := (A u.val).toLinearMap
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (hr.trans hF.symm))
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hE.trans hF.symm)).mpr hsurj
  let e := LinearEquiv.ofBijective T ⟨hinj,hsurj⟩
  let r : P.toLinearMap.range ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective P.toLinearMap.range.subtype ⟨Subtype.val_injective, fun x => ⟨⟨x,x,rfl⟩,rfl⟩⟩
  let s := tensorLineRangeEquiv u P
  refine ⟨s.symm.trans (r.trans e), ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := s.surjective v
  change T (((s.symm) (s w)).val) = _
  rw [s.symm_apply_apply]
  exact (projectivePencilMap_tensor A u w.val).symm

#print axioms fullRankGapEquiv

end CriticalEmbedding.SignedPencils.P02
