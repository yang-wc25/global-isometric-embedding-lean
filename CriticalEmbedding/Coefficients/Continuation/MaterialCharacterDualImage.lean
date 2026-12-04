module

public import CriticalEmbedding.Coefficients.Continuation.MaterialCharacterSpan
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual material character covectors span the transpose image in the
material dual, manuscript lines 1322–1325 and 1573. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set

/-- Composing the coordinate functionals with a map spans the entire image
of its algebraic transpose, including at maps of deficient rank. -/
theorem coordinateCovectorSpanIsDualImage {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {p : ℕ} (D : W →ₗ[K] (Fin p → K)) :
    Submodule.span K (Set.range fun j : Fin p => (LinearMap.proj j : (Fin p → K) →ₗ[K] K).comp D) =
      LinearMap.range D.dualMap := by
  let B := (Pi.basisFun K (Fin p)).dualBasis
  have hmap := congrArg (fun S : Submodule K (Module.Dual K (Fin p → K)) => S.map D.dualMap) B.span_eq
  change (Submodule.span K (Set.range B)).map D.dualMap = (⊤ : Submodule K _).map D.dualMap at hmap
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at hmap
  have hB (j : Fin p) : (D.dualMap ∘ B) j = (LinearMap.proj j : (Fin p → K) →ₗ[K] K).comp D := by
    ext w
    change (Pi.basisFun K (Fin p)).dualBasis j (D w) = D w j
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  rw [funext hB] at hmap
  exact hmap

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {p : ℕ}

/-- The material covectors from any selected nonzero minor, viewed in the
algebraic dual, span exactly the transpose image of the actual differential. -/
theorem materialCharacterDualImage (A : Matrix J (Fin p) ℤ) (e : Fin p ↪ J)
    (he : (A.submatrix e id).det ≠ 0) (Ψ : M → Fin p → ℝ) (x : M)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin p → ℝ) Ψ x) :
    Submodule.span ℝ (Set.range fun k : Fin p => (mvfderiv I
      (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x : TangentSpace I x →L[ℝ] ℝ).toLinearMap) =
      LinearMap.range (mvfderiv I Ψ x : TangentSpace I x →L[ℝ] (Fin p → ℝ)).toLinearMap.dualMap := by
  let D : TangentSpace I x →L[ℝ] (Fin p → ℝ) := mvfderiv I Ψ x
  let b (k : Fin p) : TangentSpace I x →L[ℝ] ℝ := mvfderiv I
    (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x
  let d (j : Fin p) : TangentSpace I x →L[ℝ] ℝ := mvfderiv I (fun y => Ψ y j) x
  let forget : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    ContinuousLinearMap.coeLM ℝ
  have hs : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range d) :=
    materialCharacterSpan A e he Ψ x hΨ
  have hsd : Submodule.span ℝ (Set.range (forget ∘ b)) =
      Submodule.span ℝ (Set.range (forget ∘ d)) := by
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span, hs]
  have hd (j : Fin p) : (forget ∘ d) j =
      (LinearMap.proj j : (Fin p → ℝ) →ₗ[ℝ] ℝ).comp D.toLinearMap := by
    let P : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have h : d j = P.comp D := (P.hasFDerivAt.hasMFDerivAt.comp x hΨ.hasMFDerivAt).mfderiv
    exact congrArg forget h
  rw [funext hd] at hsd
  exact hsd.trans (coordinateCovectorSpanIsDualImage D.toLinearMap)

/-- Its dimension is exactly the rank of the actual material differential
at this point. This identity requires no rank constancy across points. -/
theorem materialCharacterFinrank (A : Matrix J (Fin p) ℤ) (e : Fin p ↪ J)
    (he : (A.submatrix e id).det ≠ 0) (Ψ : M → Fin p → ℝ) (x : M)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin p → ℝ) Ψ x) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin p => (mvfderiv I
      (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x : TangentSpace I x →L[ℝ] ℝ).toLinearMap)) =
      Module.finrank ℝ (LinearMap.range (mvfderiv I Ψ x : TangentSpace I x →L[ℝ] (Fin p → ℝ)).toLinearMap) := by
  rw [materialCharacterDualImage A e he Ψ x hΨ, LinearMap.finrank_range_dualMap_eq_finrank_range]

#print axioms coordinateCovectorSpanIsDualImage
#print axioms materialCharacterDualImage
#print axioms materialCharacterFinrank

end CriticalEmbedding.Coefficients.Continuation
