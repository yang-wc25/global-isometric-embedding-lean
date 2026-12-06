module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

namespace CriticalEmbedding.NewBatch10

theorem span_firstJets_clm_apply_eq_top_iff {X F G ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : X → F →L[ℝ] G) (g : ι → X → F) (x : X)
    (hA : DifferentiableAt ℝ A x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hAx : (A x).IsInvertible) :
    Submodule.span ℝ (Set.range fun i ↦
      (A x (g i x), fderiv ℝ (fun y ↦ A y (g i y)) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤ := by
  obtain ⟨e, he⟩ := hAx
  have he_apply (v : F) : e v = A x v :=
    congrArg (fun C : F →L[ℝ] G ↦ C v) he
  let P : (X →L[ℝ] F) ≃L[ℝ] (X →L[ℝ] G) :=
    (ContinuousLinearEquiv.refl ℝ X).arrowCongr e
  let T : F →L[ℝ] (X →L[ℝ] G) := (fderiv ℝ A x).flip
  let E := e.skewProd P T
  let jet (i : ι) : F × (X →L[ℝ] F) := (g i x, fderiv ℝ (g i) x)
  let transformed (i : ι) : G × (X →L[ℝ] G) :=
    (A x (g i x), fderiv ℝ (fun y ↦ A y (g i y)) x)
  have hjet (i : ι) : E (jet i) = transformed i := by
    apply Prod.ext
    · exact he_apply (g i x)
    · apply ContinuousLinearMap.ext
      intro h
      calc
        e (fderiv ℝ (g i) x h) + fderiv ℝ A x h (g i x) =
            A x (fderiv ℝ (g i) x h) + fderiv ℝ A x h (g i x) :=
          congrArg (fun w : G ↦ w + fderiv ℝ A x h (g i x))
            (he_apply (fderiv ℝ (g i) x h))
        _ = fderiv ℝ (fun y ↦ A y (g i y)) x h :=
          congrArg (fun D : X →L[ℝ] G ↦ D h) (fderiv_clm_apply hA (hg i)).symm
  have hrange : Set.range transformed = Set.image E.toLinearEquiv (Set.range jet) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jet i, ⟨i, rfl⟩, hjet i⟩
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hjet i).symm⟩
  change Submodule.span ℝ (Set.range transformed) = ⊤ ↔ Submodule.span ℝ (Set.range jet) = ⊤
  rw [hrange, Submodule.span_image_linearEquiv E.toLinearEquiv]
  exact Submodule.map_eq_top_iff (e := E.toLinearEquiv) (p := Submodule.span ℝ (Set.range jet))

#print axioms span_firstJets_clm_apply_eq_top_iff

end CriticalEmbedding.NewBatch10
