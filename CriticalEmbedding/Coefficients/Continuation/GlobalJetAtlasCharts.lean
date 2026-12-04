import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasParameter
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Local smoothness of the actual globally defined finite jet perturbations.
The basis is used only to verify regularity of the existing family. The same
original parameter array remains the input of both the value and the derivative. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

variable {E H M N X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype N] [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint smoothness of the global scalar perturbation after pulling the mark
back along any smooth material chart. There is no global extension of the chart. -/
theorem contDiffOn_globalAtlasChartField (A : FiniteJetAtlas I M) (base : X → M)
    (U : Set X) (hb : ContMDiffOn 𝓘(ℝ, X) I ∞ base U) (i : N) :
    ContDiffOn ℝ ∞ (fun z : FiniteJetParameters A N × X => finiteJetField A z.1 i (base z.2))
      (univ ×ˢ U) := by
  classical
  let P := FiniteJetParameters A N
  letI : Module.Finite ℝ P := finiteJetParameters_finite A
  let b := Module.finBasis ℝ P
  let c (k : Fin (Module.finrank ℝ P)) : P →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  let S : Set (P × X) := univ ×ˢ U
  have hs : ContDiffOn ℝ ∞
      (fun z : P × X => ∑ k, c k z.1 * finiteJetField A (b k) i (base z.2)) S := by
    apply ContDiffOn.sum
    intro k _
    have hcoef : ContDiffOn ℝ ∞ (fun z : P × X => c k z.1) S :=
      ((c k).contDiff.comp contDiff_fst).contDiffOn
    have hfield := ((finiteJetField_contMDiff A (b k) i).comp_contMDiffOn hb).contDiffOn
    exact hcoef.mul (hfield.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  apply hs.congr
  intro z _
  obtain ⟨Q, hQ⟩ := exists_linear_globalAtlasJetAt (N := N) A (base z.2)
  let L : P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.proj i).comp Q)
  have heval (p : P) : finiteJetField A p i (base z.2) = L p := by
    exact congrArg (fun a : N → ℝ × (TangentSpace I (base z.2) →L[ℝ] ℝ) => (a i).1)
      (congrFun hQ p)
  simp_rw [heval]
  calc
    L z.1 = L (∑ k, b.repr z.1 k • b k) := congrArg L (b.sum_repr z.1).symm
    _ = ∑ k, c k z.1 * L (b k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
      rfl

/-- Actual chart jets of the global perturbations, with the spatial derivative
taken in the material coordinate while the global parameter is held fixed. -/
noncomputable def globalAtlasChartJets (A : FiniteJetAtlas I M) (base : X → M)
    (z : FiniteJetParameters A N × X) (i : N) : ℝ × (X →L[ℝ] ℝ) :=
  (finiteJetField A z.1 i (base z.2),
    fderiv ℝ (fun y => finiteJetField A z.1 i (base y)) z.2)

/-- The named values and their true spatial first derivatives are jointly
smooth in the same original global parameters and the material coordinate. -/
theorem contDiffOn_globalAtlasChartJets (A : FiniteJetAtlas I M) (base : X → M)
    (U : Set X) (hU : IsOpen U) (hb : ContMDiffOn 𝓘(ℝ, X) I ∞ base U) :
    ContDiffOn ℝ ∞ (globalAtlasChartJets (N := N) A base) (univ ×ˢ U) := by
  apply contDiffOn_pi.mpr
  intro i
  let P := FiniteJetParameters A N
  let S : Set (P × X) := univ ×ˢ U
  let f (z : P × X) := finiteJetField A z.1 i (base z.2)
  let j := ContinuousLinearMap.inr ℝ P X
  have hS : IsOpen S := isOpen_univ.prod hU
  have hf : ContDiffOn ℝ ∞ f S := contDiffOn_globalAtlasChartField A base U hb i
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z) S := hf.fderiv_of_isOpen hS (by simp)
  apply (hf.prodMk ((ContinuousLinearMap.precomp ℝ j).contDiff.comp_contDiffOn hd)).congr
  intro z hz
  have hdf : DifferentiableAt ℝ f z := (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hfix : HasFDerivAt (fun y : X => (z.1, y)) j z.2 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have hfull : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2) := hdf.hasFDerivAt
  have hfib : fderiv ℝ (f ∘ fun y : X => (z.1, y)) z.2 = (fderiv ℝ f z).comp j :=
    (hfull.comp z.2 hfix).fderiv
  exact congrArg (fun w : X →L[ℝ] ℝ => (f z, w)) hfib

#print axioms contDiffOn_globalAtlasChartField
#print axioms contDiffOn_globalAtlasChartJets

end CriticalEmbedding.Coefficients.Continuation
