import CriticalEmbedding.Installation.ShapeOperator
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The complete array of actual normalized shape rows

The output space carries the ordinary finite Pi norm. The derivative is
the spatial differential of this Pi-valued map, with the operator norm
from the native chart into the same finite product of bilinear forms.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.ShapeArray

open ShapeResponse ShapeOperator NormalColumns FirstJetClass PolarGap

universe k
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The same ceiling controls a finite array and its derivative whenever
it controls each output coordinate and that coordinate's derivative. -/
theorem pi_operator_bounds {κ : Type k} [Fintype κ] (T : κ → E → G) (x : E)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j, DifferentiableAt ℝ (T j) x)
    (h₀ : ∀ j, ‖T j x‖ ≤ C) (h₁ : ∀ j, ‖fderiv ℝ (T j) x‖ ≤ C) :
    DifferentiableAt ℝ (fun y j => T j y) x ∧
      ‖fun j => T j x‖ ≤ C ∧ ‖fderiv ℝ (fun y j => T j y) x‖ ≤ C := by
  refine ⟨differentiableAt_pi.mpr hd, (pi_norm_le_iff_of_nonneg hC).mpr h₀, ?_⟩
  rw [fderiv_pi hd]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro d hd'
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro j
  change ‖fderiv ℝ (T j) x d‖ ≤ C
  simpa only [hd', mul_one] using ((fderiv ℝ (T j) x).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (h₁ j) (norm_nonneg d))

private local instance jetOneNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance jetOneSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance jetTwoNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance jetTwoSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance jetThreeNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance covectorNormed : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
private local instance covectorSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
private local instance rowNormed : NormedAddCommGroup (RowForm E) := inferInstance
private local instance rowSpace : NormedSpace ℝ (RowForm E) := inferInstance
private local instance rowDerivNormed : NormedAddCommGroup (E →L[ℝ] RowForm E) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance arrayNormed {κ : Type k} [Fintype κ] :
    NormedAddCommGroup (κ → RowForm E) := inferInstance
private local instance arraySpace {κ : Type k} [Fintype κ] :
    NormedSpace ℝ (κ → RowForm E) := inferInstance
private local instance arrayDerivNormed {κ : Type k} [Fintype κ] :
    NormedAddCommGroup (E →L[ℝ] (κ → RowForm E)) := ContinuousLinearMap.toNormedAddCommGroup

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The same old and perturbed graph, normal columns, and finite input set
are shared by every output row of the multiplier. -/
def actualArray {ι κ : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : κ → ι → E → ℝ) (x : E) (j : κ) : RowForm E :=
  actualRow s f u μ ν (A j) x

omit [FiniteDimensional ℝ F] in
theorem actualArray_apply {ι κ : Type*} (s : Finset ι) (f u : E → F) (μ : ℝ)
    (ν : ι → E → F) (A : κ → ι → E → ℝ) (x : E) (j : κ) (v w : E) :
    actualArray s f u μ ν A x j v w =
      ∑ i ∈ s, A j i x * dividedEntry f u μ (ν i) v w x :=
  actualRow_apply s f u μ ν (A j) x v w

omit [FiniteDimensional ℝ F] in
theorem actualArray_fderiv_apply {ι : Type*} {κ : Type k} [Fintype κ]
    (s : Finset ι) (f u : E → F) (μ : ℝ) (ν : ι → E → F)
    (A : κ → ι → E → ℝ) (x d : E) (j : κ) (v w : E)
    (hd : ∀ l, DifferentiableAt ℝ (actualRow s f u μ ν (A l)) x) :
    (fderiv ℝ (actualArray s f u μ ν A) x d) j v w =
      fderiv ℝ (fun y => ∑ i ∈ s, A j i y * dividedEntry f u μ (ν i) v w y) x d := by
  change (fderiv ℝ (fun y l => actualRow s f u μ ν (A l) y) x d) j v w = _
  rw [fderiv_pi hd]
  exact actualRow_fderiv_apply s f u μ ν (A j) x v w d (hd j)

/-- K precedes the output index type as well as the graphs, multipliers,
columns and positive defect scale. There is no multiplier from the number
of output rows in the Pi norm. No nonemptiness assumption is needed. -/
theorem exists_uniform_actualArray_operator_bound {ι : Type*} (s : Finset ι) (B a R : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (κ : Type k) [Fintype κ], ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ ρ : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ ρ →
      ρ ≤ 1 → ρ ≤ a/6 →
      ‖rawHessian f x‖ ≤ R → ‖fderiv ℝ (rawHessian f) x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ ρ → ‖rawHessian u x‖ ≤ ρ → ‖fderiv ℝ (rawHessian u) x‖ ≤ ρ →
      ∀ (ν : ι → E → F) (A : κ → ι → E → ℝ),
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R) →
      (∀ j i, i ∈ s → DifferentiableAt ℝ (A j i) x ∧
        ‖A j i x‖ ≤ R ∧ ‖fderiv ℝ (A j i) x‖ ≤ R) →
      DifferentiableAt ℝ (actualArray s f u μ ν A) x ∧
      ‖actualArray s f u μ ν A x‖ ≤ K*ρ ∧
      ‖fderiv ℝ (actualArray s f u μ ν A) x‖ ≤ K*ρ ∧
      firstNorm (actualArray s f u μ ν A) x ≤ (2*K)*ρ := by
  obtain ⟨K,hK,hrow⟩ := exists_uniform_actualRow_operator_bound (E := E) (F := F) s B a R ha hR
  refine ⟨K,hK,?_⟩
  intro κ _ f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃ hU₁ hU₂ hU₃ ν A hcols hmult
  have h (j : κ) := hrow f u Ω hΩ hf hu x hx hfx μ ρ hμ hμ1 hρ hρ1 hs hF₂ hF₃ hU₁ hU₂ hU₃ ν (A j)
    (fun i hi => ⟨(hcols i hi).1, (hmult j i hi).1, (hcols i hi).2.1, (hcols i hi).2.2.1,
      (hcols i hi).2.2.2, (hmult j i hi).2.1, (hmult j i hi).2.2⟩)
  obtain ⟨hd,h₀,h₁⟩ := pi_operator_bounds (fun j => actualRow s f u μ ν (A j)) x
    (mul_nonneg hK.le hρ) (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2.1)
  refine ⟨hd,h₀,h₁,(add_le_add h₀ h₁).trans_eq ?_⟩
  ring

end CriticalEmbedding.Installation.ShapeArray
