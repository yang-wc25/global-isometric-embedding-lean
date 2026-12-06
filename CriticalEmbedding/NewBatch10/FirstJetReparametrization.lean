module

public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace CriticalEmbedding.NewBatch10

theorem span_firstJets_comp_eq_top_iff {X Y F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : X → Y) (g : ι → Y → F) (x : X)
    (hg : ∀ i, DifferentiableAt ℝ (g i) (φ x))
    (hφ : (fderiv ℝ φ x).IsInvertible) :
    Submodule.span ℝ (Set.range fun i ↦
      (g i (φ x), fderiv ℝ (g i ∘ φ) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i (φ x), fderiv ℝ (g i) (φ x))) = ⊤ := by
  have hdiff : DifferentiableAt ℝ φ x := differentiableAt_of_isInvertible_fderiv hφ
  obtain ⟨e, he⟩ := hφ
  have he_apply (h : X) : e h = fderiv ℝ φ x h :=
    congrArg (fun L : X →L[ℝ] Y ↦ L h) he
  let P : (Y →L[ℝ] F) ≃L[ℝ] (X →L[ℝ] F) :=
    e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ F)
  let E := (LinearEquiv.refl ℝ F).prodCongr P.toLinearEquiv
  let jet (i : ι) : F × (Y →L[ℝ] F) :=
    (g i (φ x), fderiv ℝ (g i) (φ x))
  let pulled (i : ι) : F × (X →L[ℝ] F) :=
    (g i (φ x), fderiv ℝ (g i ∘ φ) x)
  have hjet (i : ι) : E (jet i) = pulled i := by
    apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro h
      calc
        fderiv ℝ (g i) (φ x) (e h) = fderiv ℝ (g i) (φ x) (fderiv ℝ φ x h) :=
          congrArg (fun v : Y ↦ fderiv ℝ (g i) (φ x) v) (he_apply h)
        _ = fderiv ℝ (g i ∘ φ) x h :=
          congrArg (fun D : X →L[ℝ] F ↦ D h) (fderiv_comp x (hg i) hdiff).symm
  have hrange : Set.range pulled = Set.image E (Set.range jet) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jet i, ⟨i, rfl⟩, hjet i⟩
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hjet i).symm⟩
  change Submodule.span ℝ (Set.range pulled) = ⊤ ↔ Submodule.span ℝ (Set.range jet) = ⊤
  rw [hrange, Submodule.span_image_linearEquiv E]
  exact Submodule.map_eq_top_iff (e := E) (p := Submodule.span ℝ (Set.range jet))

#print axioms span_firstJets_comp_eq_top_iff

end CriticalEmbedding.NewBatch10
