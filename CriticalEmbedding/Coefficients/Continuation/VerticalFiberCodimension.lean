module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! At a smooth stratum with a defining normal-coordinate map, vertical
fiber codimension gives the rank bound of manuscript lines 1218–1229.
The normal coordinate system may have more rows than the required lower bound. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

variable {A J F P : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- In a normal chart the tangent space is the kernel of its defining functions'
derivative. The operative part of that derivative has rank at least the
codimension of the tangent space of a fiber over fixed ancillary coordinates. -/
theorem verticalRank_of_tangentFiberCodimension [FiniteDimensional ℝ J]
    (D : (A × J) →L[ℝ] F) (T : Submodule ℝ (A × J)) (hT : D.ker = T)
    (c : ℕ) (hcodim : c + Module.finrank ℝ (T.comap (LinearMap.inr ℝ A J)) ≤
      Module.finrank ℝ J) :
    c ≤ Module.finrank ℝ (LinearMap.range (D.toLinearMap.comp (LinearMap.inr ℝ A J))) := by
  have hn := (D.toLinearMap.comp (LinearMap.inr ℝ A J)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, hT] at hn
  omega

/-- The true pullback can use all the normal-coordinate equations, including
redundant rows for the vertical rank test. Its derivative contains the vertical
range and therefore has the required lower bound on rank. -/
theorem finrank_pullback_of_tangentFiberCodimension
    [FiniteDimensional ℝ J] [FiniteDimensional ℝ F]
    (anc : P → A) (jet : P → J) (eqn : A × J → F) (p : P)
    (ha : DifferentiableAt ℝ anc p) (hj : DifferentiableAt ℝ jet p)
    (he : DifferentiableAt ℝ eqn (anc p, jet p))
    (T : Submodule ℝ (A × J)) (hT : (fderiv ℝ eqn (anc p, jet p)).ker = T)
    (c : ℕ) (hcodim : c + Module.finrank ℝ (T.comap (LinearMap.inr ℝ A J)) ≤
      Module.finrank ℝ J)
    (hlift : ∀ u : J, ∃ v : P, fderiv ℝ anc p v = 0 ∧ fderiv ℝ jet p v = u) :
    c ≤ Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun z => eqn (anc z, jet z)) p).toLinearMap) := by
  let D := fderiv ℝ eqn (anc p, jet p)
  let B := fderiv ℝ (fun z => eqn (anc z, jet z)) p
  have hcomp := (he.hasFDerivAt.comp p (ha.hasFDerivAt.prodMk hj.hasFDerivAt)).fderiv
  have hsub : LinearMap.range (D.toLinearMap.comp (LinearMap.inr ℝ A J)) ≤ B.range := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hva, hvj⟩ := hlift u
    refine ⟨v, ?_⟩
    calc
      B v = D (fderiv ℝ anc p v, fderiv ℝ jet p v) := DFunLike.congr_fun hcomp v
      _ = (D.toLinearMap.comp (LinearMap.inr ℝ A J)) u := by rw [hva, hvj]; rfl
  exact (verticalRank_of_tangentFiberCodimension D T hT c hcodim).trans (Submodule.finrank_mono hsub)

#print axioms verticalRank_of_tangentFiberCodimension
#print axioms finrank_pullback_of_tangentFiberCodimension

end CriticalEmbedding.Coefficients.Continuation
