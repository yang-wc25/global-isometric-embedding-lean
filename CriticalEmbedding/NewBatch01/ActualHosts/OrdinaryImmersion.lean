module

public import CriticalEmbedding.NewBatch01.Continuation.SubmersionRankChart
public import CriticalEmbedding.NewBatch01.Continuation.RankStratumChart
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! An analytic ambient left inverse for the ordinary Schur chart. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter Topology CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k r : ℕ}

/-- The same pivot chart followed by the inverse restricted Schur coordinate change. -/
def ordinaryImmersionChart (H : OpenPartialHomeomorph E (Matrix (Fin r) (Fin r) ℝ × F))
    (S : E → Matrix (Fin r) (Fin r) ℝ) (hfirst : ∀ x, (H x).1 = S x)
    (row col : Fin k ⊕ Fin 2 ≃ Fin r) (seed : {x : E // (S x).rank = k}) :
    OpenPartialHomeomorph (RectPivotData k 2 2 × F) {x : E // (S x).rank = k} :=
  (ordinaryPivotChart row col F).trans
    (submersionPredicateChart H S hfirst (fun M => M.rank = k) seed).symm

/-- Read the concrete pivot parameters and the unchanged free variable after applying
the ambient Schur coordinates. This map is defined on the original ambient space. -/
def ordinaryImmersionRead (H : OpenPartialHomeomorph E (Matrix (Fin r) (Fin r) ℝ × F))
    (row col : Fin k ⊕ Fin 2 ≃ Fin r) (x : E) : RectPivotData k 2 2 × F :=
  ordinaryPivotRead row col F (H x)

/-- The ambient readout locally inverts the actual ordinary-host parametrization.
Its derivative splits the derivative of that parametrization at each source point. -/
theorem ordinaryImmersionChart_split_derivative
    (H : OpenPartialHomeomorph E (Matrix (Fin r) (Fin r) ℝ × F))
    (S : E → Matrix (Fin r) (Fin r) ℝ) (hfirst : ∀ x, (H x).1 = S x)
    (row col : Fin k ⊕ Fin 2 ≃ Fin r) (seed : {x : E // (S x).rank = k})
    (hH : AnalyticOnNhd ℝ H H.source) (hH' : AnalyticOnNhd ℝ H.symm H.target) :
    let e := ordinaryImmersionChart H S hfirst row col seed
    let σ := fun u => (e u).val
    let Ψ := ordinaryImmersionRead H row col
    ∀ u ∈ e.source, σ u ∈ H.source ∧ AnalyticAt ℝ σ u ∧ AnalyticAt ℝ Ψ (σ u) ∧
      (Ψ ∘ σ =ᶠ[𝓝 u] id) ∧
      (fderiv ℝ Ψ (σ u)).comp (fderiv ℝ σ u) = ContinuousLinearMap.id ℝ _ ∧
      Function.Injective (fderiv ℝ σ u) := by
  let G := ordinaryPivotChart row col F
  let p : Matrix (Fin r) (Fin r) ℝ → Prop := fun M => M.rank = k
  let R := submersionPredicateChart H S hfirst p seed
  let e := G.trans R.symm
  let σ := fun u => (e u).val
  let Ψ := ordinaryImmersionRead H row col
  intro _ _ _ u hu
  have htarget : (G u).val ∈ H.target := hu.2
  have hsource : σ u ∈ H.source := R.map_target hu.2
  have hσ : AnalyticAt ℝ σ u :=
    analyticAt_submersionPredicate_host H S hfirst p seed G u
      (analyticAt_ordinaryPivotChart row col hu.1) htarget (hH' _ htarget)
  have hΨ : AnalyticAt ℝ Ψ (σ u) :=
    ((ordinaryPivotRead row col F).analyticAt _).comp (f := H) (hH _ hsource)
  have hnear : Ψ ∘ σ =ᶠ[𝓝 u] id := by
    filter_upwards [e.open_source.mem_nhds hu] with w hw
    have heq : H (σ w) = (G w).val := congrArg Subtype.val (R.right_inv hw.2)
    change ordinaryPivotRead row col F (H (σ w)) = w
    rw [heq]
    exact (ordinaryPivotChart_symm_eq row col (G w)).symm.trans (G.left_inv hw.1)
  have hsplit : (fderiv ℝ Ψ (σ u)).comp (fderiv ℝ σ u) = ContinuousLinearMap.id ℝ _ :=
    (fderiv_comp u hΨ.differentiableAt hσ.differentiableAt).symm.trans
      ((hnear.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  refine ⟨hsource, hσ, hΨ, hnear, hsplit, ?_⟩
  have hleft : Function.LeftInverse (fderiv ℝ Ψ (σ u)) (fderiv ℝ σ u) :=
    fun v => congrArg (fun A : (RectPivotData k 2 2 × F) →L[ℝ] (RectPivotData k 2 2 × F) =>
      A v) hsplit
  exact hleft.injective

end CriticalEmbedding.NewBatch01
