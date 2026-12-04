module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The local rank transfer in manuscript lines 1218–1229. These statements work in
a chosen incidence chart. The vertical defining equations and the operative
directions that leave the ancillary data fixed are supplied by that chart. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

variable {P X A J F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the actual chart equation composed with ancillary and operative
observations preserves full row rank if the genuine allowed directions realize
each operative variation while their ancillary variation vanishes. -/
theorem surjective_fderiv_of_ancillaryFixedJetLift (anc : P → A) (jet : P → J)
    (eqn : A × J → F) (p : P) (ha : DifferentiableAt ℝ anc p)
    (hj : DifferentiableAt ℝ jet p) (he : DifferentiableAt ℝ eqn (anc p, jet p))
    (hvertical : Function.Surjective (fun u : J => fderiv ℝ eqn (anc p, jet p) (0, u)))
    (hlift : ∀ u : J, ∃ v : P, fderiv ℝ anc p v = 0 ∧ fderiv ℝ jet p v = u) :
    Function.Surjective (fderiv ℝ (fun z => eqn (anc z, jet z)) p) := by
  have h := (he.hasFDerivAt.comp p (ha.hasFDerivAt.prodMk hj.hasFDerivAt)).fderiv
  intro t
  obtain ⟨u, hu⟩ := hvertical t
  obtain ⟨v, hva, hvj⟩ := hlift u
  refine ⟨v, ?_⟩
  calc
    _ = fderiv ℝ eqn (anc p, jet p) (fderiv ℝ anc p v, fderiv ℝ jet p v) :=
      DFunLike.congr_fun h v
    _ = t := by rw [hva, hvj]; exact hu

/-- For the joint incidence in parameter and marked-source coordinates, it is
enough to furnish the ancillary-preserving lifts in the parameter directions
alone. The returned rank is for the full derivative of the composed equation. -/
theorem finrank_jointIncidence_of_ancillaryFixedParameters {c : ℕ}
    (anc : P × X → A) (jet : P × X → J) (eqn : A × J → (Fin c → ℝ)) (p : P) (x : X)
    (ha : DifferentiableAt ℝ anc (p, x)) (hj : DifferentiableAt ℝ jet (p, x))
    (he : DifferentiableAt ℝ eqn (anc (p, x), jet (p, x)))
    (hvertical : Function.Surjective
      (fun u : J => fderiv ℝ eqn (anc (p, x), jet (p, x)) (0, u)))
    (hlift : ∀ u : J, ∃ v : P,
      fderiv ℝ (fun t => anc (t, x)) p v = 0 ∧ fderiv ℝ (fun t => jet (t, x)) p v = u) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun z => eqn (anc z, jet z)) (p, x)).toLinearMap) = c := by
  let insert : P → P × X := fun t => (t, x)
  have hInsert : HasFDerivAt insert (ContinuousLinearMap.inl ℝ P X) p :=
    hasFDerivAt_prodMk_left p x
  have ha' := (ha.hasFDerivAt.comp p hInsert).fderiv
  have hj' := (hj.hasFDerivAt.comp p hInsert).fderiv
  have hsur := surjective_fderiv_of_ancillaryFixedJetLift anc jet eqn (p, x)
    ha hj he hvertical (by
      intro u
      obtain ⟨v, hva, hvj⟩ := hlift u
      refine ⟨(v, 0), ?_, ?_⟩
      · exact (DFunLike.congr_fun ha' v).symm.trans hva
      · exact (DFunLike.congr_fun hj' v).symm.trans hvj)
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_fin_fun]

#print axioms surjective_fderiv_of_ancillaryFixedJetLift
#print axioms finrank_jointIncidence_of_ancillaryFixedParameters

end CriticalEmbedding.Coefficients.Continuation
