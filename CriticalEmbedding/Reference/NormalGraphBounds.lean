import Mathlib.LinearAlgebra.Determinant
import CriticalEmbedding.Reference.GraphSeed
import CriticalEmbedding.Reference.Checks.Estimates
import GlobalEmbedding.Paper.PositiveRootOrthonormalization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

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

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped ContDiff Topology

/-- The modification is constant on the exterior of the radius-three disk.
Its radius-two core includes both distinguished equatorial preimages. -/
def stableNormalCutoff (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private theorem stableNormalCutoff_one {n : ℕ} {x : E n} (hx : ‖x‖ ≤ 2) :
    stableNormalCutoff n x = 1 :=
  (stableNormalCutoff n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, stableNormalCutoff] using hx)

private theorem stableNormalDen_pos {n : ℕ} (x : E n) :
    0 < ‖x‖ ^ 2 + (stableNormalCutoff n x) ^ 2 := by
  by_cases h : x = 0
  · subst x
    rw [stableNormalCutoff_one (by simp)]
    norm_num
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)

/-- Stereographic modification in a trivialization of the stabilized normal
bundle. The two coordinates are the old normal block and the added line. -/
def stableNormalBubbleCoordinates {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (x : E n) : E n × ℝ :=
  let c := stableNormalCutoff n x
  let d := ‖x‖ ^ 2 + c ^ 2
  ((2*c/d) • Q x, (‖x‖ ^ 2 - c ^ 2)/d)

theorem stableNormalBubbleCoordinates_smooth {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) :
    ContDiff ℝ ∞ (stableNormalBubbleCoordinates Q) := by
  have hc : ContDiff ℝ ∞ (fun x => stableNormalCutoff n x) := (stableNormalCutoff n).contDiff
  have hs : ContDiff ℝ ∞ (fun x : E n => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hd := hs.add (hc.pow 2)
  have ht : ContDiff ℝ ∞ (fun x : E n => 2 * stableNormalCutoff n x) := contDiff_const.mul hc
  have hh := (ht.div hd (fun x => (stableNormalDen_pos x).ne')).smul
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := ∞))
  exact hh.prodMk ((hs.sub (hc.pow 2)).div hd (fun x => (stableNormalDen_pos x).ne'))

theorem stableNormalBubbleCoordinates_unit {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
    ‖(stableNormalBubbleCoordinates Q x).1‖ ^ 2 +
      (stableNormalBubbleCoordinates Q x).2 ^ 2 = 1 := by
  unfold stableNormalBubbleCoordinates
  simp only [norm_smul, Q.norm_map, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [(stableNormalDen_pos x).ne'] <;> ring

theorem stableNormalBubbleCoordinates_exterior {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    {x : E n} (hx : 3 ≤ ‖x‖) : stableNormalBubbleCoordinates Q x = (0, 1) := by
  have hzero : stableNormalCutoff n x = 0 :=
    (stableNormalCutoff n).zero_of_le_dist (by simpa [stableNormalCutoff] using hx)
  have hpos : 0 < ‖x‖ := by linarith
  simp [stableNormalBubbleCoordinates, hzero, (sq_pos_of_pos hpos).ne']

/-- Every horizontal unit has exactly one preimage. Taking the two opposite
units computes both zeros needed for the perpendicular-section modification. -/
theorem stableNormalBubbleCoordinates_equator {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    {a x : E n} (ha : ‖a‖ = 1) :
    stableNormalBubbleCoordinates Q x = (a, 0) ↔ x = Q.symm a := by
  constructor
  · intro h
    have hheight := congrArg Prod.snd h
    change (‖x‖^2 - (stableNormalCutoff n x)^2) /
      (‖x‖^2 + (stableNormalCutoff n x)^2) = 0 at hheight
    have heq := (div_eq_iff (stableNormalDen_pos x).ne').mp hheight
    have hsq : ‖x‖^2 = (stableNormalCutoff n x)^2 := by linarith
    have hb : stableNormalCutoff n x ≤ 1 := (stableNormalCutoff n).le_one
    have hnon := (stableNormalCutoff n).nonneg' x
    have hbound := pow_le_pow_left₀ hnon hb 2
    have hx : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
    have hc := stableNormalCutoff_one hx
    rw [hc] at hsq
    have hcoord := congrArg Prod.fst h
    change (2 * stableNormalCutoff n x /
      (‖x‖ ^ 2 + (stableNormalCutoff n x)^2)) • Q x = a at hcoord
    rw [hc, hsq] at hcoord
    norm_num at hcoord
    calc
      x = Q.symm (Q x) := (Q.symm_apply_apply x).symm
      _ = Q.symm a := congrArg Q.symm hcoord
  · rintro rfl
    have hx : ‖Q.symm a‖ = 1 := (Q.symm.norm_map a).trans ha
    have hc := stableNormalCutoff_one (x := Q.symm a) (by linarith)
    simp [stableNormalBubbleCoordinates, hc, hx, ha]
    <;> norm_num

/-- In the stereographic target chart the local disk map is literally the
chosen orthogonal map. Its derivative controls each preimage with its sign. -/
def stableNormalStereographicRead {n : ℕ} (p : E n × ℝ) : E n :=
  (1 - p.2)⁻¹ • p.1

theorem stableNormalBubble_read {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    {x : E n} (hx : ‖x‖ ≤ 2) :
    stableNormalStereographicRead (stableNormalBubbleCoordinates Q x) = Q x := by
  have hc := stableNormalCutoff_one hx
  have hd : (‖x‖ ^ 2 + 1) ≠ 0 := by positivity
  have he : 1 - (‖x‖ ^ 2 - 1)/(‖x‖ ^ 2 + 1) = 2/(‖x‖ ^ 2 + 1) := by
    field_simp <;> ring
  simp only [stableNormalStereographicRead, stableNormalBubbleCoordinates, hc, one_pow,
    mul_one, he, smul_smul]
  rw [inv_mul_cancel₀ (div_ne_zero (by norm_num) hd), one_smul]

theorem stableNormalBubble_chartDerivative {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    {x : E n} (hx : ‖x‖ < 2) :
    fderiv ℝ (stableNormalStereographicRead ∘ stableNormalBubbleCoordinates Q) x =
      Q.toContinuousLinearEquiv.toContinuousLinearMap := by
  have heq : (stableNormalStereographicRead ∘ stableNormalBubbleCoordinates Q) =ᶠ[𝓝 x] Q := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
    exact stableNormalBubble_read Q hy.le
  rw [heq.fderiv_eq]
  exact Q.toContinuousLinearEquiv.toContinuousLinearMap.fderiv

/-- The actual unit field in the Euclidean stabilization. -/
def stableNormalBubble {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (x : E n) : E (n+1) :=
  let p := stableNormalBubbleCoordinates Q x
  graphConcat n 1 (p.1, p.2 • e)

theorem stableNormalBubble_unit {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    (e : E 1) (he : ‖e‖ = 1) (x : E n) : ‖stableNormalBubble Q e x‖ = 1 := by
  have h : ‖stableNormalBubble Q e x‖^2 = 1 := by
    unfold stableNormalBubble
    rw [graphConcat_norm_sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    exact stableNormalBubbleCoordinates_unit Q x
  nlinarith [norm_nonneg (stableNormalBubble Q e x)]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference

open Filter Topology in
/-- In a disk chart, projecting the old unit vector to the perpendicular of
a moving unit normal gives zeros precisely over the two poles. At the positive
pole its derivative is the negative of the normal derivative. At the negative
pole it is that derivative itself. -/
theorem normal_projection_pole_jets {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a : Y) (ha : ‖a‖ = 1) {N : X → Y} {x : X} {L : X →L[ℝ] Y}
    (hN : HasFDerivAt N L x) (hunit : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1) :
    let w (y : X) := a - inner ℝ a (N y) • N y
    (∀ᶠ y in 𝓝 x, ((ℝ ∙ N y)ᗮ).starProjection a = w y) ∧
      (w x = 0 ↔ N x = a ∨ N x = -a) ∧
      (N x = a → HasFDerivAt w (-L) x) ∧
      (N x = -a → HasFDerivAt w L x) := by
  intro w
  have hproj : ∀ᶠ y in 𝓝 x, ((ℝ ∙ N y)ᗮ).starProjection a = w y := by
    filter_upwards [hunit] with y hy
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hy,
      real_inner_comm a (N y)]
  have hnx := hunit.self_of_nhds
  have hzeros : w x = 0 ↔ N x = a ∨ N x = -a := by
    constructor
    · intro hz
      have he : a = inner ℝ a (N x) • N x := sub_eq_zero.mp hz
      have hm : |inner ℝ a (N x)| = 1 := by
        simpa only [norm_smul, Real.norm_eq_abs, hnx, mul_one, ha] using (congrArg norm he).symm
      by_cases hc : 0 ≤ inner ℝ a (N x)
      · rw [abs_of_nonneg hc] at hm
        left
        simpa only [hm, one_smul] using he.symm
      · rw [abs_of_neg (lt_of_not_ge hc)] at hm
        have hm' : inner ℝ a (N x) = -1 := by linarith
        have he' : a = -N x := by simpa only [hm', neg_one_smul] using he
        exact Or.inr (by rw [he', neg_neg])
    · rintro (hx | hx) <;> simp [w, hx, real_inner_self_eq_norm_sq, ha]
  have hsq : (fun y ↦ ‖N y‖ ^ 2) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    hunit.mono fun y hy ↦ by simp [hy]
  have hdouble : 2 • (innerSL ℝ (N x)).comp L = 0 :=
    hN.norm_sq.fderiv.symm.trans (hsq.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := x) 1))
  have horth (u : X) : inner ℝ (N x) (L u) = 0 := by
    rw [two_smul] at hdouble
    have hh := DFunLike.congr_fun hdouble u
    change inner ℝ (N x) (L u) + inner ℝ (N x) (L u) = (0 : ℝ) at hh
    linarith
  have hpole (t : ℝ) (ht : t ≠ 0) (hx : N x = t • a) :
      HasFDerivAt w (-(t • L)) x := by
    have hmap : (innerSL ℝ a).comp L = 0 := by
      ext u
      have h := horth u
      rw [hx, real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left ht
    have hφ : HasFDerivAt (fun y ↦ inner ℝ a (N y)) (0 : X →L[ℝ] ℝ) x := by
      rw [← hmap]
      exact (innerSL ℝ a).hasFDerivAt.comp x hN
    have hvalue : inner ℝ a (N x) = t := by
      rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
      ring
    have hprod : ((fun y ↦ inner ℝ a (N y)) • N) = (fun y ↦ inner ℝ a (N y) • N y) := by
      funext y
      rfl
    simpa only [w, hprod, hvalue, ContinuousLinearMap.zero_smulRight, add_zero]
      using (hφ.smul hN).const_sub a
  refine ⟨hproj, hzeros, ?_, ?_⟩
  · intro hx
    simpa only [one_smul] using hpole 1 one_ne_zero (by simpa using hx)
  · intro hx
    simpa only [neg_one_smul, neg_neg] using hpole (-1) (by norm_num) (by simpa using hx)

open Filter Topology in
/-- The actual perpendicular projection for the compactly supported disk
modification has exactly two simple zeros, at the two equatorial preimages. -/
theorem stableNormalBubble_projection_two_regular_zeros {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1) :
    let N := stableNormalBubble Q e
    let A := graphLeft n 1 a
    let W (x : E n) := ((ℝ ∙ N x)ᗮ).starProjection A
    (∀ x, W x = 0 ↔ x = Q.symm a ∨ x = Q.symm (-a)) ∧
      ∀ x, W x = 0 → Function.Injective (fderiv ℝ W x) := by
  intro N A W
  let b := stableNormalBubbleCoordinates Q
  let T : (E n × ℝ) →L[ℝ] E (n + 1) :=
    (graphConcat n 1).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ (E n) ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ e).comp (ContinuousLinearMap.snd ℝ (E n) ℝ)))
  have he0 : e ≠ 0 := by intro hz; simp [hz] at he
  have hiT : Function.Injective T := by
    rintro ⟨v, t⟩ ⟨w, u⟩ hvu
    have h : (v, t • e) = (w, u • e) := (graphConcat n 1).injective hvu
    apply Prod.ext (congrArg Prod.fst h)
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp ((sub_smul t u e).trans (sub_eq_zero.mpr (congrArg Prod.snd h)))).resolve_right he0
  have hT0 (d : E n) : T (d, 0) = graphLeft n 1 d := by
    change graphConcat n 1 (d, (0 : ℝ) • e) = graphConcat n 1 (d, 0)
    rw [zero_smul]
  have hN : N = T ∘ b := rfl
  have hb : ContDiff ℝ ∞ b := stableNormalBubbleCoordinates_smooth Q
  have hNs : ContDiff ℝ ∞ N := by
    rw [hN]
    exact T.contDiff.comp hb
  have hunit (x : E n) : ‖N x‖ = 1 := stableNormalBubble_unit Q e he x
  have hA : ‖A‖ = 1 := ((graphLeft n 1).norm_map a).trans ha
  have hpole (d : E n) (hd : ‖d‖ = 1) (x : E n) :
      N x = graphLeft n 1 d ↔ x = Q.symm d := by
    rw [← hT0 d]
    change T (b x) = T (d, 0) ↔ _
    rw [hiT.eq_iff]
    exact stableNormalBubbleCoordinates_equator Q hd
  have hplus (x : E n) : N x = A ↔ x = Q.symm a := hpole a ha x
  have hminus (x : E n) : N x = -A ↔ x = Q.symm (-a) := by
    simpa only [map_neg] using hpole (-a) (by simpa only [norm_neg] using ha) x
  let L (x : E n) := fderiv ℝ N x
  have hjet (x : E n) := normal_projection_pole_jets A hA
    ((hNs.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
    (Filter.Eventually.of_forall hunit)
  have hzeros (x : E n) : W x = 0 ↔ x = Q.symm a ∨ x = Q.symm (-a) := by
    change ((ℝ ∙ N x)ᗮ).starProjection A = 0 ↔ _
    rw [(hjet x).1.self_of_nhds, (hjet x).2.1, hplus x, hminus x]
  have hin (d : E n) (hd : ‖d‖ = 1) : Function.Injective (L (Q.symm d)) := by
    let x := Q.symm d
    have hbx : b x = (d, 0) := (stableNormalBubbleCoordinates_equator Q hd).mpr rfl
    have hx : ‖x‖ < 2 := by rw [show ‖x‖ = ‖d‖ from Q.symm.norm_map d, hd]; norm_num
    have hs : DifferentiableAt ℝ (stableNormalStereographicRead (n := n)) (b x) := by
      change DifferentiableAt ℝ (fun p : E n × ℝ ↦ (1 - p.2)⁻¹ • p.1) (b x)
      apply ((differentiableAt_const.sub differentiableAt_snd).inv ?_).smul differentiableAt_fst
      rw [hbx]
      norm_num
    have hbc : DifferentiableAt ℝ b x := (hb.differentiable (by simp)).differentiableAt
    have hchart := stableNormalBubble_chartDerivative Q hx
    change fderiv ℝ (stableNormalStereographicRead ∘ b) x = Q.toContinuousLinearEquiv.toContinuousLinearMap at hchart
    rw [fderiv_comp x hs hbc] at hchart
    have hi : Function.Injective (fderiv ℝ b x) := by
      intro u v huv
      apply Q.injective
      exact (DFunLike.congr_fun hchart u).symm.trans
        ((congrArg (fderiv ℝ stableNormalStereographicRead (b x)) huv).trans
          (DFunLike.congr_fun hchart v))
    change Function.Injective (fderiv ℝ N x)
    rw [hN, fderiv_comp x T.differentiableAt hbc, T.fderiv]
    exact hiT.comp hi
  refine ⟨hzeros, ?_⟩
  intro x hx
  obtain hp | hm := (hzeros x).mp hx
  · have hder := ((hjet x).1.fderiv_eq (𝕜 := ℝ)).trans (((hjet x).2.2.1 ((hplus x).mpr hp)).fderiv)
    rw [hder]
    intro u v huv
    apply (hp.symm ▸ hin a ha)
    exact neg_injective huv
  · have hder := ((hjet x).1.fderiv_eq (𝕜 := ℝ)).trans (((hjet x).2.2.2 ((hminus x).mpr hm)).fderiv)
    rw [hder]
    exact hm.symm ▸ hin (-a) (by simpa only [norm_neg] using ha)

open Filter Topology in
/-- Use the same ordered disk and stabilized coordinates at both simple zeros.
The augmented derivative of the projected section at the negative pole has
determinant equal to that at the positive pole times the parity of the disk
dimension. The last column in each determinant is the actual moving unit. -/
theorem stableNormalBubble_pole_determinants {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1) :
    let N := stableNormalBubble Q e
    let C := (graphConcat n 1).symm
    let W (x : E n) := C (((ℝ ∙ N x)ᗮ).starProjection (graphLeft n 1 a))
    let D (x : E n) := (fderiv ℝ W x).toLinearMap.coprod
      ((innerSL ℝ e).smulRight (C (N x))).toLinearMap
    (D (Q.symm (-a))).det = (-1 : ℝ)^n * (D (Q.symm a)).det := by
  intro N C W D
  let b := stableNormalBubbleCoordinates Q
  let u (x : E n) := ((b x).1, (b x).2 • e)
  let β (x : E n) := inner ℝ a (b x).1
  let p := Q.symm a
  let R : E n →L[ℝ] E n := (-1 : ℝ) • ContinuousLinearMap.id ℝ (E n)
  let J := R.prodMap (ContinuousLinearMap.id ℝ (E 1))
  have hN (x : E n) : C (N x) = u x := (graphConcat n 1).symm_apply_apply _
  have hA : C (graphLeft n 1 a) = (a, 0) := (graphConcat n 1).symm_apply_apply _
  have hnorm (x : E n) : ‖N x‖ = 1 := stableNormalBubble_unit Q e he x
  have hW (x : E n) : W x = (a, 0) - β x • u x := by
    change C (((ℝ ∙ N x)ᗮ).starProjection (graphLeft n 1 a)) = _
    have hβ : inner ℝ (N x) (graphLeft n 1 a) = β x := by
      change inner ℝ (graphConcat n 1 (u x)) (graphConcat n 1 (a, 0)) = _
      rw [graphConcat_inner, inner_zero_right, add_zero, real_inner_comm]
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ (hnorm x),
      hβ, map_sub, map_smul, hN, hA]
  have hb : ContDiff ℝ ∞ b := stableNormalBubbleCoordinates_smooth Q
  have hu : ContDiff ℝ ∞ u := hb.fst.prodMk (hb.snd.smul contDiff_const)
  have hβs : ContDiff ℝ ∞ β := contDiff_const.inner ℝ hb.fst
  have hWs : ContDiff ℝ ∞ W := by
    rw [show W = (fun x ↦ (a, 0) - β x • u x) from funext hW]
    exact contDiff_const.sub (hβs.smul hu)
  have huNeg (x : E n) (hx : ‖x‖ ≤ 2) : u (-x) = J (u x) := by
    have hneg : ‖-x‖ ≤ 2 := by simpa only [norm_neg] using hx
    change ((b (-x)).1, (b (-x)).2 • e) = ((-1 : ℝ) • (b x).1, (b x).2 • e)
    simp [b, stableNormalBubbleCoordinates, stableNormalCutoff_one hx, stableNormalCutoff_one hneg]
  have hJA : J (a, 0) = -(a, 0) := by
    change ((-1 : ℝ) • a, (0 : E 1)) = -(a, 0)
    simp
  have hWNeg (x : E n) (hx : ‖x‖ ≤ 2) : W (-x) = -J (W x) := by
    have hh := congrArg Prod.fst (huNeg x hx)
    change (b (-x)).1 = (-1 : ℝ) • (b x).1 at hh
    have hβn : β (-x) = -β x := by
      change inner ℝ a (b (-x)).1 = -inner ℝ a (b x).1
      rw [hh, real_inner_smul_right, neg_one_mul]
    rw [hW, hW, hβn, huNeg x hx, map_sub, map_smul, hJA, neg_smul, sub_neg_eq_add,
      neg_sub, sub_neg_eq_add, add_comm]
  have hp : ‖p‖ < 2 := by rw [show ‖p‖ = ‖a‖ from Q.symm.norm_map a, ha]; norm_num
  have hgerm : W ∘ R =ᶠ[𝓝 p] (-J) ∘ W := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hp] with y hy
    change W ((-1 : ℝ) • y) = -J (W y)
    rw [neg_one_smul]
    exact hWNeg y hy.le
  have hRs (x : E n) : R x = -x := neg_one_smul _ _
  have hd := hgerm.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((hWs.differentiable (by simp)).differentiableAt) R.differentiableAt,
    fderiv_comp p (-J).differentiableAt ((hWs.differentiable (by simp)).differentiableAt),
    R.fderiv, (-J).fderiv, hRs] at hd
  have hDNeg (v : E n) : fderiv ℝ W (-p) v = J (fderiv ℝ W p v) := by
    have hv := DFunLike.congr_fun hd v
    change fderiv ℝ W (-p) (R v) = -J (fderiv ℝ W p v) at hv
    rwa [hRs, map_neg, neg_inj] at hv
  have hD : D (-p) = J.toLinearMap.comp (D p) := by
    apply LinearMap.ext
    rintro ⟨v, t⟩
    change fderiv ℝ W (-p) v + inner ℝ e t • C (N (-p)) =
      J (fderiv ℝ W p v + inner ℝ e t • C (N p))
    rw [hN, hN, hDNeg, huNeg p hp.le, map_add, map_smul]
  have hdet : J.toLinearMap.det = (-1 : ℝ)^n := by
    change LinearMap.det (((-1 : ℝ) • (LinearMap.id : E n →ₗ[ℝ] E n)).prodMap
      (LinearMap.id : E 1 →ₗ[ℝ] E 1)) = _
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    simp
  change (D (Q.symm (-a))).det = (-1 : ℝ)^n * (D p).det
  rw [map_neg, hD, LinearMap.det_comp, hdet]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped ContDiff Topology

private def normalPairAxisCutoff : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

/-- Relative cancellation of the standard pair on the tube. The transverse
coordinates stay fixed, and the deformation is supported in a bounded box. -/
def normalPairDeformation {r : ℕ} (s : ℝ) (p : ℝ × E r) : ℝ × E r :=
  (p.1^2 - 1 + 2*s*normalPairAxisCutoff p.1*stableNormalCutoff r p.2, p.2)

theorem normalPairDeformation_smooth {r : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E r) => normalPairDeformation z.1 z.2) := by
  have haxis : ContDiff ℝ ∞ (fun p : ℝ => normalPairAxisCutoff p) := normalPairAxisCutoff.contDiff
  have hcross : ContDiff ℝ ∞ (fun p : E r => stableNormalCutoff r p) := (stableNormalCutoff r).contDiff
  unfold normalPairDeformation
  fun_prop

theorem normalPairDeformation_exterior {r : ℕ} (s : ℝ) {p : ℝ × E r}
    (outside : 3 ≤ ‖p.1‖ ∨ 3 ≤ ‖p.2‖) :
    normalPairDeformation s p = normalPairDeformation 0 p := by
  rcases outside with hx | hy
  · have h : normalPairAxisCutoff p.1 = 0 := normalPairAxisCutoff.zero_of_le_dist
      (by simpa [normalPairAxisCutoff] using hx)
    simp [normalPairDeformation, h]
  · have h : stableNormalCutoff r p.2 = 0 := (stableNormalCutoff r).zero_of_le_dist
      (by simpa [stableNormalCutoff] using hy)
    simp [normalPairDeformation, h]

theorem normalPairDeformation_initial_zeros {r : ℕ} (p : ℝ × E r) :
    normalPairDeformation 0 p = 0 ↔ p = (-1, 0) ∨ p = (1, 0) := by
  rcases p with ⟨u,v⟩
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change v = 0 at h₂
    simp [normalPairDeformation] at h₁
    have hr : (u-1)*(u+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hr with hpos | hneg
    · exact Or.inr (Prod.ext (by linarith) h₂)
    · exact Or.inl (Prod.ext (by linarith) h₂)
  · rintro (h | h) <;> rw [h] <;> norm_num [normalPairDeformation, Prod.ext_iff]

theorem normalPairDeformation_final_ne_zero {r : ℕ} (p : ℝ × E r) :
    normalPairDeformation 1 p ≠ 0 := by
  rcases p with ⟨u,v⟩
  intro h
  have h₂ := congrArg Prod.snd h
  change v = 0 at h₂
  subst v
  have h₁ := congrArg Prod.fst h
  change u^2 - 1 + 2*1*normalPairAxisCutoff u*stableNormalCutoff r 0 = 0 at h₁
  rw [stableNormalCutoff_one (by simp)] at h₁
  by_cases near : ‖u‖ ≤ 2
  · have haxis : normalPairAxisCutoff u = 1 := normalPairAxisCutoff.one_of_mem_closedBall
      (by simpa only [mem_closedBall, dist_zero_right, normalPairAxisCutoff] using near)
    rw [haxis] at h₁
    nlinarith [sq_nonneg u]
  · have hfar : 2 < |u| := lt_of_not_ge near
    have hsq : (2:ℝ)^2 < |u|^2 := by
      simpa only [pow_two] using mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) hfar
    rw [sq_abs] at hsq
    nlinarith [normalPairAxisCutoff.nonneg' u]

/-- Relative smoothing of an actual nowhere-zero collar extension, with an
explicit radius preserving nonvanishing. The original values on the closed
collar are unchanged. -/
theorem smoothNonzeroExtension_eqOn {n q : ℕ} {f : E n → E q}
    (hf : Continuous f) (away : ∀ x, f x ≠ 0) {S U : Set (E n)}
    (closed : IsClosed S) (collar : U ∈ 𝓝ˢ S) (smooth : ContDiffOn ℝ ∞ f U) :
    ∃ g : E n → E q, ContDiff ℝ ∞ g ∧ EqOn g f S ∧ ∀ x, g x ≠ 0 := by
  obtain ⟨g, hg, close, agree, _⟩ := hf.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) hf.norm
    (fun x => norm_pos_iff.mpr (away x)) closed collar smooth
  refine ⟨g, hg, agree, ?_⟩
  intro x hx
  have bad := close x
  rw [hx, dist_zero_left] at bad
  exact (lt_irrefl _) bad

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped ContDiff Topology

private def normalDiskDirection {n : ℕ} (z : {x : E n // x ≠ 0}) :
    sphere (0 : E n) 1 :=
  ⟨NormedSpace.normalize z.1, by
    simpa only [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize_eq_one_iff.mpr z.2⟩

/-- Extend a boundary nullhomotopy by a radial collar. The extension is
constant on the half disk and agrees pointwise with the prescribed sphere map. -/
theorem normalDiskExtension_of_nullhomotopy {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (b : Y) (f : C(sphere (0 : E n) 1, Y))
    (H : (ContinuousMap.const _ b).Homotopy f) :
    ∃ fill : C(E n, Y), (∀ x : sphere (0 : E n) 1, fill x = f x) ∧
      ∀ x : E n, ‖x‖ ≤ 1/2 → fill x = b := by
  classical
  let fill : E n → Y := fun x =>
    if h : x = 0 then b else H.extend (2*‖x‖-1) (normalDiskDirection ⟨x,h⟩)
  have core (x : E n) (hx : ‖x‖ ≤ 1/2) : fill x = b := by
    by_cases z : x = 0
    · simp [fill,z]
    · simp only [fill,dif_neg z]
      exact H.extend_apply_of_le_zero (by linarith) _
  have dir : Continuous (normalDiskDirection (n:=n)) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.2)).smul
      continuous_subtype_val
  have punct : ContinuousOn fill {x | x ≠ 0} := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun z : {x : E n // x ≠ 0} => fill z.1)
    have hcomp : Continuous fun z : {x : E n // x ≠ 0} =>
        H.extend.uncurry (2*‖z.1‖-1, normalDiskDirection z) :=
      H.extend.uncurry.continuous.comp
        (((continuous_const.mul continuous_subtype_val.norm).sub continuous_const).prodMk dir)
    apply hcomp.congr
    intro z
    simp [fill,z.2,ContinuousMap.uncurry]
  have all : Continuous fill := continuous_iff_continuousAt.mpr fun x => by
    by_cases zero : x = 0
    · subst x
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖(0:E n)‖ < 1/2 by norm_num)] with y hy
      exact core y hy.le
    · have near := (isClosed_singleton : IsClosed ({0} : Set (E n))).isOpen_compl.mem_nhds
          (show x ∈ ({0} : Set (E n))ᶜ from zero)
      exact punct.continuousAt near
  refine ⟨⟨fill,all⟩,?_,core⟩
  intro x
  have hnorm : ‖x.1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.2
  have hx : x.1 ≠ 0 := by intro h; simp [h] at hnorm
  have same : normalDiskDirection ⟨x.1,hx⟩ = x :=
    Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one hnorm)
  change fill x.1 = _
  simp only [fill,dif_neg hx,same]
  exact H.extend_apply_of_one_le (by linarith) x

/-- The nonzero boundary trace of the section on a disk chart. -/
def normalDiskBoundaryTrace {n q : ℕ} {f : E n → E q} (hf : Continuous f)
    (outside : ∀ x : E n, 1 ≤ ‖x‖ → f x ≠ 0) :
    C(sphere (0 : E n) 1, {v : E q // v ≠ 0}) :=
  ⟨fun x => ⟨f x.1, outside x.1 (by
      have h : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
      exact h.ge)⟩,
   (hf.comp continuous_subtype_val).subtype_mk _⟩

/-- Fill the disk in the punctured fiber, glue it to the original section
on the unit sphere, and smooth relatively. Every value on the exterior of
the radius-two disk is the original value. -/
theorem smoothNonzeroDiskReplacement {n q : ℕ} {f : E n → E q}
    (hf : ContDiff ℝ ∞ f) (outside : ∀ x : E n, 1 ≤ ‖x‖ → f x ≠ 0)
    (b : {v : E q // v ≠ 0})
    (H : (ContinuousMap.const _ b).Homotopy (normalDiskBoundaryTrace hf.continuous outside)) :
    ∃ g : E n → E q, ContDiff ℝ ∞ g ∧ EqOn g f {x | 2 ≤ ‖x‖} ∧ ∀ x, g x ≠ 0 := by
  classical
  obtain ⟨fill,boundary,_⟩ := normalDiskExtension_of_nullhomotopy b _ H
  let joined := fun x : E n => if ‖x‖ ≤ 1 then (fill x).1 else f x
  have cont : Continuous joined := by
    apply continuous_if_le continuous_norm continuous_const
        (continuous_subtype_val.comp fill.continuous).continuousOn hf.continuous.continuousOn
    intro x hx
    exact congrArg Subtype.val (boundary ⟨x,by simpa only [mem_sphere,dist_zero_right] using hx⟩)
  have nz (x : E n) : joined x ≠ 0 := by
    by_cases hin : ‖x‖ ≤ 1
    · simpa only [joined,if_pos hin] using (fill x).2
    · simpa only [joined,if_neg hin] using outside x (le_of_not_ge hin)
  have agree : EqOn joined f {x | 1 < ‖x‖} := fun x hx => if_neg (not_le_of_gt hx)
  have closed : IsClosed {x : E n | 2 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have collar : {x : E n | 1 < ‖x‖} ∈ 𝓝ˢ {x : E n | 2 ≤ ‖x‖} := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    exact (isOpen_lt continuous_const continuous_norm).mem_nhds
      ((by norm_num : (1:ℝ) < 2).trans_le hx)
  obtain ⟨g,reg,same,avoid⟩ := smoothNonzeroExtension_eqOn cont nz closed collar
    (hf.contDiffOn.congr agree)
  refine ⟨g,reg,?_,avoid⟩
  intro x hx
  exact (same hx).trans (agree ((by norm_num : (1:ℝ)<2).trans_le hx))

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped Topology

/-- On a sufficiently small sphere around any simple zero, the actual
nonzero section is homotopic in the punctured fiber to its Jacobian.
The inverse Jacobian identifies the section with the identity plus an
error of at most half the radius, uniformly over the interpolation. -/
theorem simpleZero_sphereHomotopy {n : ℕ} {f : E n → E n} (cont : Continuous f)
    (p : E n) (zero : f p = 0) (A : E n ≃L[ℝ] E n)
    (deriv : HasFDerivAt f A.toContinuousLinearMap p) :
    ∃ r : ℝ, 0 < r ∧ ∃ L F : C(sphere (0 : E n) r, {v : E n // v ≠ 0}),
      (∀ z, (L z).1 = A z.1) ∧ (∀ z, (F z).1 = f (p+z.1)) ∧
        Nonempty (L.Homotopy F) := by
  have compD := A.symm.toContinuousLinearMap.hasFDerivAt.comp p deriv
  have idD : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E n) := by ext z; simp
  rw [idD] at compD
  have half := (hasFDerivAt_iff_isLittleO_nhds_zero.mp compD).bound
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨R, Rpos, close⟩ := Metric.mem_nhds_iff.mp half
  let r := R/2
  have rpos : 0 < r := half_pos Rpos
  have rlt : r < R := half_lt_self Rpos
  have radius (z : sphere (0:E n) r) : ‖z.1‖ = r := by
    simpa only [mem_sphere,dist_zero_right] using z.2
  let path := fun v : ℝ × E n => A (v.2 + v.1 • (A.symm (f (p + v.2)) - v.2))
  have path_cont : Continuous path := by
    apply A.continuous.comp
    exact continuous_snd.add (continuous_fst.smul
      ((A.symm.continuous.comp (cont.comp (continuous_const.add continuous_snd))).sub continuous_snd))
  have avoids (t : Set.Icc (0:ℝ) 1) (z : sphere (0:E n) r) : path (t.1,z.1) ≠ 0 := by
    have hz : z.1 ∈ ball (0:E n) R := by simpa [mem_ball, dist_zero_right, radius z] using rlt
    have bound : ‖A.symm (f (p+z.1)) - z.1‖ ≤ 1/2*‖z.1‖ := by
      simpa only [Function.comp_apply,zero,map_zero,sub_zero,ContinuousLinearMap.id_apply] using close hz
    intro van
    have van' : z.1 + t.1 • (A.symm (f (p+z.1)) - z.1) = 0 := A.injective (van.trans A.map_zero.symm)
    have neg : z.1 = -(t.1 • (A.symm (f (p+z.1)) - z.1)) := by
      rw [← zero_sub (t.1 • (A.symm (f (p+z.1)) - z.1)), ← van', add_sub_cancel_right]
    have hle : ‖z.1‖ ≤ ‖A.symm (f (p+z.1)) - z.1‖ := calc
      ‖z.1‖ = ‖t.1 • (A.symm (f (p+z.1)) - z.1)‖ := (congrArg norm neg).trans (norm_neg _)
      _ = t.1 * ‖A.symm (f (p+z.1)) - z.1‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) t.2.2
    rw [radius z] at hle bound
    linarith
  let H : C(Set.Icc (0:ℝ) 1 × sphere (0:E n) r, {v : E n // v ≠ 0}) :=
    ⟨fun x => ⟨path (x.1.1,x.2.1), avoids x.1 x.2⟩,
      (path_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let L := H.comp ((ContinuousMap.const (sphere (0:E n) r) (0 : Set.Icc (0:ℝ) 1)).prodMk (ContinuousMap.id _))
  let F := H.comp ((ContinuousMap.const (sphere (0:E n) r) (1 : Set.Icc (0:ℝ) 1)).prodMk (ContinuousMap.id _))
  refine ⟨r,rpos,L,F,?_,?_,⟨{ toContinuousMap := H, map_zero_left := fun _ => rfl,
    map_one_left := fun _ => rfl }⟩⟩
  · intro z
    change A (z.1 + (0:ℝ) • (A.symm (f (p+z.1)) - z.1)) = A z.1
    simp
  · intro z
    change A (z.1 + (1:ℝ) • (A.symm (f (p+z.1)) - z.1)) = f (p+z.1)
    rw [one_smul,add_comm,sub_add_cancel,A.apply_symm_apply]

end CriticalEmbedding.Reference
