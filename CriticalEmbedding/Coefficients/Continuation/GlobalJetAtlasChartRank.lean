import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasCharts

/-! The original global array is a parameter submersion in every material chart
containing the mark, independently of which local plateau supplied its jets. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [Fintype N] [T2Space M] [IsManifold I ∞ M]

/-- In an arbitrary material chart at the marked point, the differential of
the actual chart-jet array is onto at any original global parameter. -/
theorem surjective_fderiv_globalAtlasChartJets (A : FiniteJetAtlas I M) (c z : M)
    (hz : z ∈ (extChartAt I c).source) (p : FiniteJetParameters A N) :
    Function.Surjective (fderiv ℝ (fun q : FiniteJetParameters A N =>
      globalAtlasChartJets A (extChartAt I c).symm (q, extChartAt I c z)) p) := by
  let e := extChartAt I c
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt hz
  let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z))
  have hT : (T : TangentSpace I z →L[ℝ] E) = mvfderiv I e z := by
    unfold mvfderiv
    rw [← hD]
    rfl
  obtain ⟨Q, hQ⟩ := exists_linear_globalAtlasJetAt (N := N) A z
  let B : (ℝ × (TangentSpace I z →L[ℝ] ℝ)) →L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      ((ContinuousLinearMap.precomp ℝ (T.symm : E →L[ℝ] TangentSpace I z)).comp
        (ContinuousLinearMap.snd ℝ ℝ _))
  let R : FiniteJetParameters A N →L[ℝ] (N → ℝ × (E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi fun i => B.comp ((ContinuousLinearMap.proj i).comp Q)
  have hlookup : (fun q : FiniteJetParameters A N =>
      globalAtlasChartJets A e.symm (q, e z)) = (fun q => R q) := by
    funext q i
    have qi : Q q i = (finiteJetField A q i z, mvfderiv I (finiteJetField A q i) z) :=
      (congrFun (congrFun hQ q) i).symm
    change (finiteJetField A q i (e.symm (e z)),
      fderiv ℝ (finiteJetField A q i ∘ e.symm) (e z)) = B (Q q i)
    rw [qi, e.left_inv hz]
    apply Prod.ext
    · rfl
    have hh := mvfderiv_eq_chart_first hz ((finiteJetField_contMDiff A q i).mdifferentiableAt (by simp))
    change fderiv ℝ (finiteJetField A q i ∘ e.symm) (e z) =
      (mvfderiv I (finiteJetField A q i) z).comp (T.symm : E →L[ℝ] TangentSpace I z)
    rw [hh, ← hT]
    ext v
    change _ = fderiv ℝ (finiteJetField A q i ∘ e.symm) (e z) (T (T.symm v))
    rw [T.apply_symm_apply]
  change Function.Surjective (fderiv ℝ (fun q => globalAtlasChartJets A e.symm (q, e z)) p)
  rw [hlookup, R.fderiv]
  have hsur : Function.Surjective (fun q => Q q) := by
    rw [← hQ]
    exact finiteJetField_firstJet_surjective A z
  intro t
  obtain ⟨q, hq⟩ := hsur (fun i => ((t i).1, (t i).2.comp (T : TangentSpace I z →L[ℝ] E)))
  refine ⟨q, ?_⟩
  funext i
  change B (Q q i) = t i
  have hi : Q q i = ((t i).1, (t i).2.comp (T : TangentSpace I z →L[ℝ] E)) := congrFun hq i
  rw [hi]
  apply Prod.ext
  · rfl
  ext v
  change (t i).2 (T (T.symm v)) = (t i).2 v
  rw [T.apply_symm_apply]

#print axioms surjective_fderiv_globalAtlasChartJets

end CriticalEmbedding.Coefficients.Continuation
