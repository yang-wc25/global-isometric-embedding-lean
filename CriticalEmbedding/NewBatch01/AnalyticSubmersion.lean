module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection

/-!
# Completion of the actual analytic Schur submersion

The entries of the Schur block are retained as the first coordinates. An actual
surjective differential determines the number of free coordinates. The local analytic
inverse simultaneously recovers the original point and gives the prescribed block.
-/

@[expose] public noncomputable section

open Filter Topology Module

namespace CriticalEmbedding.NewBatch01

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Complete the given onto first-coordinate map by precisely its kernel dimension
of real coordinates. -/
theorem exists_linear_coordinate_completion (T : E →L[ℝ] F) (ht : Function.Surjective T) :
    ∃ A : E ≃L[ℝ] F × (Fin (finrank ℝ T.ker) → ℝ), ∀ x, (A x).1 = T x := by
  classical
  obtain ⟨K, hK⟩ := T.ker.exists_isCompl
  let P := T.ker.projectionOnto K hK
  have hker : IsCompl T.ker P.ker := by simpa [P] using hK
  let e := LinearMap.equivProdOfSurjectiveOfIsCompl T.toLinearMap P
    (LinearMap.range_eq_top.mpr ht) (Submodule.range_projectionOnto hK) hker
  let b : T.ker ≃L[ℝ] (Fin (finrank ℝ T.ker) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  exact ⟨e.toContinuousLinearEquiv.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr b),
    fun _ => rfl⟩

/-- A centered analytic submersion admits genuine local analytic coordinates in which
its first component is exactly the given map. Both inverse identities use the same
coordinate completion, and the derivative of the inverse is the inverse completion. -/
theorem exists_analytic_submersion_chart (S : E → F) (T : E →L[ℝ] F)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ (A : E ≃L[ℝ] F × (Fin (finrank ℝ T.ker) → ℝ))
      (φ : F × (Fin (finrank ℝ T.ker) → ℝ) → E) (ε : ℝ),
      0 < ε ∧ (∀ x, (A x).1 = T x) ∧ φ 0 = 0 ∧
      HasFDerivAt φ A.symm.toContinuousLinearMap 0 ∧
      AnalyticOnNhd ℝ φ (Metric.ball 0 ε) ∧
      (∀ z ∈ Metric.ball 0 ε, (S (φ z), (A (φ z)).2) = z) ∧
      (∀ᶠ x in 𝓝 0, φ (S x, (A x).2) = x) := by
  obtain ⟨A,hA⟩ := exists_linear_coordinate_completion T ht
  let P := (ContinuousLinearMap.snd ℝ F (Fin (finrank ℝ T.ker) → ℝ)).comp A.toContinuousLinearMap
  let H := fun x : E => (S x, P x)
  have hH : AnalyticAt ℝ H 0 := ha.prod (P.analyticAt 0)
  have hH0 : H 0 = 0 := by simp [H, h0]
  have hprod : T.prod P = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (hA x).symm rfl
  have hD : HasFDerivAt H A.toContinuousLinearMap 0 := by
    rw [← hprod]
    exact hd.prodMk P.hasFDerivAt
  have hD' : HasStrictFDerivAt H A.toContinuousLinearMap 0 := hD.fderiv ▸ hH.hasStrictFDerivAt
  let φ := hD'.localInverse H A 0
  let e := hD'.toOpenPartialHomeomorph H
  have hp : AnalyticAt ℝ φ (H 0) :=
    e.analyticAt_symm' hD'.mem_toOpenPartialHomeomorph_source hH hD.fderiv
  have hp0 : AnalyticAt ℝ φ 0 := hH0 ▸ hp
  have hright : ∀ᶠ z in 𝓝 0, H (φ z) = z := hH0 ▸ hD'.eventually_right_inverse
  have hnear := hp0.eventually_analyticAt.and hright
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨A,φ,ε,hε,hA,?_,?_,fun z hz => (he hz).1,fun z hz => (he hz).2,?_⟩
  · exact hH0 ▸ hD'.localInverse_apply_image
  · exact hH0 ▸ hD'.to_localInverse.hasFDerivAt
  · exact hD'.eventually_left_inverse

end CriticalEmbedding.NewBatch01
