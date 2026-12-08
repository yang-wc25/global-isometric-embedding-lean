import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent

/-! The normal derivative is invariant under simultaneous invertible changes
of its source and target, including its whole allowed variation family. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P03
open scoped Classical InnerProductSpace

section NormalTransport

variable {V V' H H' P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Both changes act on every variation. The orbit decomposition transports
the true normal block without identifying its orthogonal projections. -/
theorem angular_normal_of_conjugacy
    (B : V →L[ℝ] H) (B' : V' →L[ℝ] H')
    (D : P →L[ℝ] V →L[ℝ] H) (D' : P →L[ℝ] V' →L[ℝ] H')
    (l : V ≃L[ℝ] V') (e : H ≃L[ℝ] H')
    (base : ∀ x,B' (l x)=e (B x))
    (family : ∀ p x,D' p (l x)=e (D p x))
    (onto : Surjective ((rankQNormalBlock B).comp D)) :
    Surjective ((rankQNormalBlock B').comp D') := by
  apply (angular_normal_surjective_iff_decomposition B' D').mpr
  intro F
  let pull := e.symm.toContinuousLinearMap.comp (F.comp l.toContinuousLinearMap)
  obtain ⟨p,U,A,equation⟩ := (angular_normal_surjective_iff_decomposition B D).mp onto pull
  refine ⟨p,
    e.toContinuousLinearMap.comp (U.comp e.symm.toContinuousLinearMap),
    l.toContinuousLinearMap.comp (A.comp l.symm.toContinuousLinearMap),?_⟩
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := l.surjective y
  have original := congrArg e (DFunLike.congr_fun equation x)
  change e (D p x+U (B x)+B (A x))=e (e.symm (F (l x))) at original
  simp only [map_add,ContinuousLinearEquiv.apply_symm_apply] at original
  change D' p (l x)+e (U (e.symm (B' (l x))))+
    B' (l (A (l.symm (l x))))=F (l x)
  simpa only [family,base,l.symm_apply_apply,e.symm_apply_apply] using original

/-- The same identity gives both directions; no isometry is required. -/
theorem angular_normal_conjugacy_iff
    (B : V →L[ℝ] H) (B' : V' →L[ℝ] H')
    (D : P →L[ℝ] V →L[ℝ] H) (D' : P →L[ℝ] V' →L[ℝ] H')
    (l : V ≃L[ℝ] V') (e : H ≃L[ℝ] H')
    (base : ∀ x,B' (l x)=e (B x))
    (family : ∀ p x,D' p (l x)=e (D p x)) :
    Surjective ((rankQNormalBlock B).comp D) ↔
      Surjective ((rankQNormalBlock B').comp D') := by
  refine ⟨angular_normal_of_conjugacy B B' D D' l e base family,?_⟩
  intro onto
  apply angular_normal_of_conjugacy B' B D' D l.symm e.symm
  · intro y
    apply e.injective
    simpa only [l.apply_symm_apply,e.apply_symm_apply] using (base (l.symm y)).symm
  · intro p y
    apply e.injective
    simpa only [l.apply_symm_apply,e.apply_symm_apply] using (family p (l.symm y)).symm
  · exact onto

end NormalTransport


#print axioms angular_normal_of_conjugacy
#print axioms angular_normal_conjugacy_iff

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
