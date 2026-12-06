module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace CriticalEmbedding.NewBatch10

theorem span_firstJets_smul_eq_top_iff {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : X → ℝ) (g : ι → X → F) (x : X)
    (hη : DifferentiableAt ℝ η x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hηx : η x ≠ 0) :
    Submodule.span ℝ (Set.range fun i ↦
      (η x • g i x, fderiv ℝ (fun y ↦ η y • g i y) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤ := by
  let u : ℝˣ := Units.mk0 (η x) hηx
  let e₁ : F ≃L[ℝ] F := u • ContinuousLinearEquiv.refl ℝ F
  let e₂ : (X →L[ℝ] F) ≃L[ℝ] (X →L[ℝ] F) :=
    u • ContinuousLinearEquiv.refl ℝ (X →L[ℝ] F)
  let T : F →L[ℝ] (X →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ X F (fderiv ℝ η x)
  let E := e₁.skewProd e₂ T
  let jet (i : ι) : F × (X →L[ℝ] F) := (g i x, fderiv ℝ (g i) x)
  let weighted (i : ι) : F × (X →L[ℝ] F) :=
    (η x • g i x, fderiv ℝ (fun y ↦ η y • g i y) x)
  have hjet (i : ι) : E (jet i) = weighted i := by
    apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro h
      exact congrArg (fun D : X →L[ℝ] F ↦ D h) (fderiv_fun_smul hη (hg i)).symm
  have hrange : Set.range weighted = Set.image E.toLinearEquiv (Set.range jet) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jet i, ⟨i, rfl⟩, hjet i⟩
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hjet i).symm⟩
  change Submodule.span ℝ (Set.range weighted) = ⊤ ↔ Submodule.span ℝ (Set.range jet) = ⊤
  rw [hrange, Submodule.span_image_linearEquiv E.toLinearEquiv]
  exact Submodule.map_eq_top_iff (e := E.toLinearEquiv) (p := Submodule.span ℝ (Set.range jet))

#print axioms span_firstJets_smul_eq_top_iff

end CriticalEmbedding.NewBatch10
