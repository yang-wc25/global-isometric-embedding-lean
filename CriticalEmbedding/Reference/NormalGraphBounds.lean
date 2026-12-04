import CriticalEmbedding.Reference.GraphSeed
import CriticalEmbedding.Reference.Checks.Estimates
import GlobalEmbedding.Paper.PositiveRootOrthonormalization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Normal projection of all vertical coordinates of the actual graph

For a horizontal tangent plane `V` and its vertical slope `T`, all subspaces,
distances and projections are taken in the fixed Euclidean target `E (m+q)`.
The lower bound of TeX 317–323 follows by minimizing distance to the graph.
-/

noncomputable section
open Set Manifold
open scoped MatrixOrder
namespace CriticalEmbedding.Reference

variable {m q : ℕ} {V : Submodule ℝ (E m)}

/-- The graph inclusion over a horizontal subspace in the fixed target. -/
def graphTangentLift (T : V →L[ℝ] E q) : V →L[ℝ] E (m+q) :=
  (graphConcat m q).toContinuousLinearMap.comp (V.subtypeL.prod T)

def graphTangentPlane (T : V →L[ℝ] E q) : Submodule ℝ (E (m+q)) :=
  LinearMap.range (graphTangentLift T).toLinearMap

/-- Restrict the true graph-normal orthogonal projector to the vertical block. -/
def graphVerticalNormal (T : V →L[ℝ] E q) : E q →L[ℝ] E (m+q) :=
  (graphTangentPlane T)ᗮ.starProjection.comp (graphRight m q).toContinuousLinearMap

theorem vertical_to_graph_norm_sq (T : V →L[ℝ] E q) (v : E q) (y : V) :
    ‖graphRight m q v - graphTangentLift T y‖^2 = ‖y‖^2 + ‖v - T y‖^2 := by
  change ‖graphConcat m q (0,v) - graphConcat m q (↑y,T y)‖^2 = _
  rw [← map_sub]
  change ‖graphConcat m q (0 - (y : E m), v - T y)‖^2 = _
  rw [graphConcat_norm_sq, zero_sub, norm_neg]
  rfl

/-- The minimum over the graph is attained at the tangent projection; the
actual normal projection furnishes its value. -/
theorem graphVerticalNormal_norm_sq_isLeast (T : V →L[ℝ] E q) (v : E q) :
    IsLeast (Set.range (fun y : V => ‖y‖^2 + ‖v - T y‖^2)) (‖graphVerticalNormal T v‖^2) := by
  let K := graphTangentPlane T
  let z := graphRight m q v
  have hJ : graphVerticalNormal T v = Kᗮ.starProjection z := rfl
  have hmem : K.starProjection z ∈ LinearMap.range (graphTangentLift T).toLinearMap :=
    K.starProjection_apply_mem z
  obtain ⟨w, hw⟩ := hmem
  constructor
  · refine ⟨w, ?_⟩
    change ‖w‖^2 + ‖v - T w‖^2 = _
    rw [← vertical_to_graph_norm_sq, hJ, K.starProjection_orthogonal_val]
    change ‖z - graphTangentLift T w‖^2 = ‖z - K.starProjection z‖^2
    exact congrArg (fun t : E (m+q) => ‖z - t‖^2) hw
  · rintro _ ⟨y,rfl⟩
    have hy : graphTangentLift T y ∈ K := ⟨y,rfl⟩
    have hz : Kᗮ.starProjection (graphTangentLift T y) = 0 := by
      rw [K.starProjection_orthogonal_val, K.starProjection_eq_self_iff.mpr hy, sub_self]
    have h := Kᗮ.norm_starProjection_apply_le (z - graphTangentLift T y)
    rw [map_sub, hz, sub_zero] at h
    change _ ≤ ‖y‖^2 + ‖v - T y‖^2
    rw [← vertical_to_graph_norm_sq, hJ]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Quantitative lower singular-value estimate on the entire vertical block. -/
theorem graphVerticalNormal_lower (T : V →L[ℝ] E q) (v : E q) :
    ‖v‖^2 ≤ (1+‖T‖^2) * ‖graphVerticalNormal T v‖^2 := by
  obtain ⟨y, hy⟩ := (graphVerticalNormal_norm_sq_isLeast T v).1
  change ‖y‖^2 + ‖v - T y‖^2 = _ at hy
  have h : ‖v‖ ≤ ‖v - T y‖ + ‖T‖ * ‖y‖ := calc
    ‖v‖ = ‖(v - T y) + T y‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - T y‖ + ‖T y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (T.le_opNorm _) _
  rw [← hy, add_comm (‖y‖^2)]
  exact Phase1Check.graph_bound (norm_nonneg v) h

theorem graphVerticalNormal_injective (T : V →L[ℝ] E q) :
    Function.Injective (graphVerticalNormal T) := by
  intro v w hv
  have hzero : graphVerticalNormal T (v-w) = 0 := by rw [map_sub, hv, sub_self]
  have h := graphVerticalNormal_lower T (v-w)
  rw [hzero, norm_zero] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (v-w)]

/-- The `q` columns prior to polar normalization. -/
def graphNormalColumns (T : V →L[ℝ] E q) (i : Fin q) : E (m+q) :=
  graphVerticalNormal T ((EuclideanSpace.basisFun (Fin q) ℝ) i)

theorem graphNormalColumns_linearIndependent (T : V →L[ℝ] E q) :
    LinearIndependent ℝ (graphNormalColumns T) :=
  (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal.linearIndependent.map'
    (graphVerticalNormal T).toLinearMap (LinearMap.ker_eq_bot.mpr (graphVerticalNormal_injective T))

/-- The explicit positive inverse Gram-root gives orthonormal normal columns
and reconstructs the original columns at every index, also for `q=0`. -/
theorem graphNormalColumns_polar (T : V →L[ℝ] E q) :
    let P := CFC.sqrt (Matrix.gram ℝ (graphNormalColumns T))
    let e : Fin q → E (m+q) := fun i => ∑ j, P⁻¹ j i • graphNormalColumns T j
    Orthonormal ℝ e ∧
      Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range (graphNormalColumns T)) ∧
      ∀ j, ∑ i, P i j • e i = graphNormalColumns T j :=
  GlobalEmbedding.Paper.positive_root_orthonormalization _ (graphNormalColumns_linearIndependent T)

/-- Restrict the inverse of the injective horizontal derivative to its actual
image and compose with the height derivative. -/
def slopeOfHorizontalInjection {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A : U →ₗ[ℝ] E m) (B : U →ₗ[ℝ] E q) (hA : Function.Injective A) :
    LinearMap.range A →L[ℝ] E q :=
  (B.comp (LinearEquiv.ofInjective A hA).symm.toLinearMap).toContinuousLinearMap

theorem graphTangentPlane_eq_range_of_components {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A : U →ₗ[ℝ] E m) (B : U →ₗ[ℝ] E q) (D : U →ₗ[ℝ] E (m+q))
    (hA : Function.Injective A) (hD : ∀ v, D v = graphConcat m q (A v, B v)) :
    graphTangentPlane (slopeOfHorizontalInjection A B hA) = LinearMap.range D := by
  let H := LinearEquiv.ofInjective A hA
  have he (v : U) :
      graphTangentLift (slopeOfHorizontalInjection A B hA) (H v) = D v := by
    change graphConcat m q (A v, B (H.symm (H v))) = D v
    rw [H.symm_apply_apply, hD]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := H.surjective w
    exact ⟨v,(he v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨H v,he v⟩

/-- The tangent plane in the estimates is the range of the derivative of the
original graph itself, with the actual height scale included in its slope. -/
theorem graphTangentPlane_referenceGraph {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] {u : M → E m} {b : M → E q} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)) (δ : ℝ) :
    let A := (mvfderiv 𝓘(ℝ, E n) u x).toLinearMap
    let B := (δ • mvfderiv 𝓘(ℝ, E n) b x).toLinearMap
    let hA : Function.Injective A := (NormedSpace.fromTangentSpace (u x)).injective.comp hi
    graphTangentPlane (slopeOfHorizontalInjection A B hA) =
      LinearMap.range (mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x).toLinearMap := by
  apply graphTangentPlane_eq_range_of_components
  exact mvfderiv_referenceGraph hu hb δ

/-- From the point of view of a normal vector the projected and original
vertical readings have the same inner product. -/
theorem inner_graphVerticalNormal_of_normal (T : V →L[ℝ] E q) {w : E (m+q)}
    (hw : w ∈ (graphTangentPlane T)ᗮ) (v : E q) :
    inner ℝ (graphVerticalNormal T v) w = inner ℝ (graphRight m q v) w := by
  let K := (graphTangentPlane T)ᗮ
  change inner ℝ (K.starProjection (graphRight m q v)) w = _
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr hw]

/-- The orthogonal complement of the projected vertical columns within the
normal space is precisely the original horizontal normal, included as `(z,0)`. -/
theorem normal_orthogonal_to_vertical_iff (T : V →L[ℝ] E q) (w : E (m+q)) :
    w ∈ (graphTangentPlane T)ᗮ ∧ w ∈ (LinearMap.range (graphVerticalNormal T).toLinearMap)ᗮ ↔
      ∃ z : Vᗮ, w = graphLeft m q z := by
  constructor
  · rintro ⟨hw, hv⟩
    obtain ⟨⟨u,b⟩, rfl⟩ := (graphConcat m q).surjective w
    have horth (v : E q) : inner ℝ (graphRight m q v) (graphConcat m q (u,b)) = 0 := by
      rw [← inner_graphVerticalNormal_of_normal T hw v]
      exact hv _ ⟨v,rfl⟩
    have hb : inner ℝ b b = 0 := by simpa [graphRight_apply, graphConcat_inner] using horth b
    have hb0 : b = 0 := inner_self_eq_zero.mp hb
    subst b
    have hu : u ∈ Vᗮ := by
      intro y hy
      have h := hw (graphTangentLift T ⟨y,hy⟩) ⟨⟨y,hy⟩,rfl⟩
      change inner ℝ (graphConcat m q (y,T ⟨y,hy⟩)) (graphConcat m q (u,0)) = 0 at h
      simpa only [graphConcat_inner, inner_zero_right, add_zero] using h
    exact ⟨⟨u,hu⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    have hn : graphLeft m q (z : E m) ∈ (graphTangentPlane T)ᗮ := by
      rintro _ ⟨y,rfl⟩
      change inner ℝ (graphConcat m q ((y:E m),T y)) (graphConcat m q ((z:E m),0)) = 0
      rw [graphConcat_inner, inner_zero_right, add_zero]
      exact z.property _ y.property
    refine ⟨hn, ?_⟩
    rintro _ ⟨v,rfl⟩
    change inner ℝ (graphVerticalNormal T v) (graphLeft m q (z : E m)) = 0
    rw [inner_graphVerticalNormal_of_normal T hn]
    simp [graphRight_apply, graphLeft_apply, graphConcat_inner]

end CriticalEmbedding.Reference
