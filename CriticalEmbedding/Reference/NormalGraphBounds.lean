import CriticalEmbedding.Reference.NearbyPlanePolar
import GlobalEmbedding.Paper.ImmersionNormalRank
import Mathlib.LinearAlgebra.Determinant
import CriticalEmbedding.Reference.GraphSeed
import CriticalEmbedding.Reference.Checks.Estimates
import GlobalEmbedding.Paper.PositiveRootOrthonormalization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix
import GlobalEmbedding.Paper.AvoidanceDifferentiableImageNull
import CriticalEmbedding.Installation.PulseRotation
import CriticalEmbedding.NewBatch10.SectionZeroDerivative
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

open Filter
open scoped ContDiff Topology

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
    refine Prod.ext ?_ ?_
    · change v = w
      exact congrArg (fun z : E n × E 1 ↦ z.1) h
    change t = u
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
      have hd0 : (1:ℝ) - (b x).2 ≠ 0 := by rw [hbx]; norm_num
      exact (((differentiableAt_const (1:ℝ)).sub differentiableAt_snd).inv hd0).smul differentiableAt_fst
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
  have hg (x : E n) : W =ᶠ[𝓝 x] (fun y ↦ A - inner ℝ A (N y) • N y) := (hjet x).1
  refine ⟨hzeros, ?_⟩
  intro x hx
  obtain hp | hm := (hzeros x).mp hx
  · have hder := ((hg x).fderiv_eq (𝕜 := ℝ)).trans (((hjet x).2.2.1 ((hplus x).mpr hp)).fderiv)
    rw [hder]
    intro u v huv
    apply (hp.symm ▸ hin a ha)
    exact neg_injective huv
  · have hder := ((hg x).fderiv_eq (𝕜 := ℝ)).trans (((hjet x).2.2.2 ((hminus x).mpr hm)).fderiv)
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
  have hRs (x : E n) : R x = -x := by
    change (-1 : ℝ) • x = -x
    exact neg_one_smul ℝ x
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

open Filter Topology in
/-- The same augmented determinant at the positive pole is nonzero. Its
first block is injective and perpendicular to the unit last column, so the
parity relation compares two genuine local signs. -/
theorem stableNormalBubble_pole_determinant_ne_zero {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1) :
    let N := stableNormalBubble Q e
    let C := (graphConcat n 1).symm
    let W (x : E n) := C (((ℝ ∙ N x)ᗮ).starProjection (graphLeft n 1 a))
    let D (x : E n) := (fderiv ℝ W x).toLinearMap.coprod
      ((innerSL ℝ e).smulRight (C (N x))).toLinearMap
    (D (Q.symm a)).det ≠ 0 := by
  intro N C W D
  let p := Q.symm a
  let A := graphLeft n 1 a
  let S (x : E n) := ((ℝ ∙ N x)ᗮ).starProjection A
  let L := fderiv ℝ N p
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hN : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hunit (y : E n) : ‖N y‖ = 1 := stableNormalBubble_unit Q e he y
  have hA : ‖A‖ = 1 := ((graphLeft n 1).norm_map a).trans ha
  have hNp : N p = A := by
    change graphConcat n 1 ((stableNormalBubbleCoordinates Q p).1,
      (stableNormalBubbleCoordinates Q p).2 • e) = graphConcat n 1 (a, 0)
    rw [(stableNormalBubbleCoordinates_equator Q ha).mpr rfl]
    simp
  have hdN : HasFDerivAt N L p := ((hN.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hj := normal_projection_pole_jets A hA hdN (Filter.Eventually.of_forall hunit)
  have hS : HasFDerivAt S (-L) p := (hj.2.2.1 hNp).congr_of_eventuallyEq hj.1
  have hW : HasFDerivAt W (C.toContinuousLinearMap.comp (-L)) p :=
    C.toContinuousLinearMap.hasFDerivAt.comp p hS
  have hregular := stableNormalBubble_projection_two_regular_zeros Q e he a ha
  have hi : Function.Injective (-L) := hS.fderiv ▸ hregular.2 p ((hregular.1 p).mpr (Or.inl rfl))
  have hsq : (fun y ↦ ‖N y‖ ^ 2) =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) :=
    Filter.Eventually.of_forall fun y ↦ by simp [hunit]
  have hdouble : 2 • (innerSL ℝ (N p)).comp L = 0 :=
    hdN.norm_sq.fderiv.symm.trans (hsq.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := p) 1))
  have hperp (v : E n) : inner ℝ (N p) (L v) = 0 := by
    rw [two_smul] at hdouble
    have h := DFunLike.congr_fun hdouble v
    change inner ℝ (N p) (L v) + inner ℝ (N p) (L v) = (0 : ℝ) at h
    linarith
  have hev : Function.Injective (innerSL ℝ e) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (innerSL ℝ e).toLinearMap) (by simp)).mpr
    intro r
    refine ⟨r • e, ?_⟩
    change inner ℝ e (r • e) = r
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  apply mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
  apply not_not_intro
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨v, t⟩ hk
  have hlin : -(L v) + inner ℝ e t • N p = 0 := by
    apply C.injective
    rw [map_add, map_smul, map_zero]
    change (C.toContinuousLinearMap.comp (-L)) v + inner ℝ e t • C (N p) = 0
    rw [← hW.fderiv]
    exact hk
  have hc : inner ℝ e t = 0 := by
    have h := congrArg (inner ℝ (N p)) hlin
    simpa only [inner_add_right, inner_neg_right, hperp, neg_zero, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one,
      inner_zero_right] using h
  have hv : (-L) v = 0 := by
    change -(L v) = 0
    simpa only [hc, zero_smul, add_zero] using hlin
  exact Prod.ext (hi (hv.trans (map_zero (-L)).symm))
    (hev (hc.trans (map_zero (innerSL ℝ e)).symm))

open scoped ContDiff in
/-- Smoothness of the actual projected disk section, including the exterior
where the moving unit is constant. -/
theorem stableNormalBubble_projection_smooth {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    (e : E 1) (he : ‖e‖ = 1) (a : E n) :
    ContDiff ℝ ∞ (fun x ↦ ((ℝ ∙ stableNormalBubble Q e x)ᗮ).starProjection (graphLeft n 1 a)) := by
  let N := stableNormalBubble Q e
  let A := graphLeft n 1 a
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hN : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hW : (fun x ↦ ((ℝ ∙ N x)ᗮ).starProjection A) =
      (fun x ↦ A - inner ℝ (N x) A • N x) := by
    funext x
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ (stableNormalBubble_unit Q e he x)]
  change ContDiff ℝ ∞ (fun x ↦ ((ℝ ∙ N x)ᗮ).starProjection A)
  rw [hW]
  exact contDiff_const.sub ((hN.inner ℝ contDiff_const).smul hN)

/-- The determinant in fixed disk coordinates of the section derivative with
the unit normal as its last column. -/
def stableNormalBubblePoleDet {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1)
    (a x : E n) : ℝ :=
  let N := stableNormalBubble Q e
  let C := (graphConcat n 1).symm
  let W (y : E n) := C (((ℝ ∙ N y)ᗮ).starProjection (graphLeft n 1 a))
  LinearMap.det ((fderiv ℝ W x).toLinearMap.coprod ((innerSL ℝ e).smulRight (C (N x))).toLinearMap)

open Filter Topology in
/-- Choosing an orthogonal domain reparametrization multiplies the positive
pole determinant by its actual determinant, in the same target coordinates. -/
theorem stableNormalBubble_pole_determinant_precomp {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] E n)
    (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1) :
    stableNormalBubblePoleDet Q e a (Q.symm a) =
      stableNormalBubblePoleDet (LinearIsometryEquiv.refl ℝ (E n)) e a a * Q.toLinearMap.det := by
  let J := LinearIsometryEquiv.refl ℝ (E n)
  let p := Q.symm a
  let C := (graphConcat n 1).symm
  let A := graphLeft n 1 a
  let N (T : E n ≃ₗᵢ[ℝ] E n) := stableNormalBubble T e
  let W (T : E n ≃ₗᵢ[ℝ] E n) (x : E n) := C (((ℝ ∙ N T x)ᗮ).starProjection A)
  let D (T : E n ≃ₗᵢ[ℝ] E n) (x : E n) := (fderiv ℝ (W T) x).toLinearMap.coprod
    ((innerSL ℝ e).smulRight (C (N T x))).toLinearMap
  have hp : ‖p‖ < 2 := by rw [show ‖p‖ = ‖a‖ from Q.symm.norm_map a, ha]; norm_num
  have hbase : Q p = a := Q.apply_symm_apply _
  have hg : N Q =ᶠ[𝓝 p] N J ∘ Q := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hp] with x hx
    have hQx : ‖Q x‖ ≤ 2 := (Q.norm_map x).le.trans hx.le
    change stableNormalBubble Q e x = stableNormalBubble J e (Q x)
    simp only [stableNormalBubble, stableNormalBubbleCoordinates, stableNormalCutoff_one hx.le,
      stableNormalCutoff_one hQx, Q.norm_map, J] <;> rfl
  have hN : N Q p = N J a := by simpa only [Function.comp_apply, hbase] using hg.self_of_nhds
  have hgW : W Q =ᶠ[𝓝 p] W J ∘ Q := hg.mono fun x hx ↦
    congrArg (fun v : E (n + 1) ↦ C (((ℝ ∙ v)ᗮ).starProjection A)) hx
  have hs : ContDiff ℝ ∞ (W J) := C.toContinuousLinearMap.contDiff.comp
    (stableNormalBubble_projection_smooth J e he a)
  have hcomp : HasFDerivAt ((W J) ∘ Q)
      ((fderiv ℝ (W J) (Q p)).comp Q.toContinuousLinearEquiv.toContinuousLinearMap) p :=
    ((hs.differentiable (by simp)).differentiableAt (x := Q p)).hasFDerivAt.comp p
      Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hd := (hgW.fderiv_eq (𝕜 := ℝ)).trans hcomp.fderiv
  rw [hbase] at hd
  have hD : D Q p = (D J a).comp (Q.toLinearMap.prodMap (LinearMap.id : E 1 →ₗ[ℝ] E 1)) := by
    apply LinearMap.ext
    rintro ⟨v, t⟩
    change fderiv ℝ (W Q) p v + inner ℝ e t • C (N Q p) =
      fderiv ℝ (W J) a (Q v) + inner ℝ e t • C (N J a)
    rw [hd, hN] <;> rfl
  change (D Q p).det = (D J a).det * Q.toLinearMap.det
  rw [hD, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

private theorem exists_stableNormal_disk_reflection (n : ℕ) (hn : 0 < n) :
    ∃ R : E n ≃ₗᵢ[ℝ] E n, R.toLinearMap.det = -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let C := (graphConcat k 1).toLinearEquiv
  let V : E 1 ≃ₗ[ℝ] E 1 := (LinearIsometryEquiv.neg ℝ).toLinearEquiv
  let S := (LinearEquiv.refl ℝ (E k)).prodCongr V
  let R := C.symm.trans (S.trans C)
  have hr (z : E (k + 1)) : ‖R z‖ = ‖z‖ := by
    obtain ⟨⟨u, v⟩, rfl⟩ := C.surjective z
    have hpair : R (C (u, v)) = C (u, -v) := by
      change C (S (C.symm (C (u, v)))) = _
      rw [C.symm_apply_apply] <;> rfl
    rw [hpair]
    have hsq : ‖C (u, -v)‖ ^ 2 = ‖C (u, v)‖ ^ 2 := by
      change ‖graphConcat k 1 (u, -v)‖ ^ 2 = ‖graphConcat k 1 (u, v)‖ ^ 2
      rw [graphConcat_norm_sq, graphConcat_norm_sq, norm_neg]
    nlinarith [norm_nonneg (C (u, -v)), norm_nonneg (C (u, v))]
  let A : E (k + 1) ≃ₗᵢ[ℝ] E (k + 1) := { R with norm_map' := hr }
  have hS : S.toLinearMap = (LinearMap.id : E k →ₗ[ℝ] E k).prodMap
      ((-1 : ℝ) • (LinearMap.id : E 1 →ₗ[ℝ] E 1)) := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    exact Prod.ext rfl (neg_one_smul ℝ v).symm
  refine ⟨A, ?_⟩
  change LinearMap.det (C.toLinearMap.comp (S.toLinearMap.comp C.symm.toLinearMap)) = _
  rw [LinearMap.det_conj, hS, LinearMap.det_prodMap, LinearMap.det_smul]
  simp

/-- The disk modification can realize either sign at the positive equatorial
pole. Both choices concern the determinant of the actual projected section in
the same coordinates; reversing just the last domain coordinate exchanges
their signs. -/
theorem exists_stableNormalBubble_opposite_pole_signs {n : ℕ}
    (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1) :
    ∃ Qpos Qneg : E n ≃ₗᵢ[ℝ] E n,
      0 < stableNormalBubblePoleDet Qpos e a (Qpos.symm a) ∧
      stableNormalBubblePoleDet Qneg e a (Qneg.symm a) =
        -stableNormalBubblePoleDet Qpos e a (Qpos.symm a) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hn : 0 < n := by
    simpa using (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E n)).mpr ⟨a, ha0⟩
  obtain ⟨R, hR⟩ := exists_stableNormal_disk_reflection n hn
  let I := LinearIsometryEquiv.refl ℝ (E n)
  let d := stableNormalBubblePoleDet I e a a
  have hne : d ≠ 0 := stableNormalBubble_pole_determinant_ne_zero I e he a ha
  have hflip : stableNormalBubblePoleDet R e a (R.symm a) = -d := by
    rw [stableNormalBubble_pole_determinant_precomp R e he a ha, hR, mul_neg_one]
  by_cases hp : 0 < d
  · exact ⟨I, R, hp, hflip⟩
  · refine ⟨R, I, ?_, ?_⟩
    · rw [hflip]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)
    · rw [hflip, neg_neg] <;> rfl

open scoped ContDiff in
/-- In a varying, possibly oblique normal trivialization, project the transported
disk section perpendicular to the transported first column. The actual physical
projection is smooth and has precisely the original two regular zeros. The
statement is local in the trivialization, as required on a manifold chart. -/
theorem stableNormalBubble_projection_in_varying_frame {n k : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1)
    (T : E n → E (n+1) →L[ℝ] E k) (x : E n)
    (hT : ContDiffAt ℝ ∞ T x) (hinj : Function.Injective (T x)) :
    let N := stableNormalBubble Q e
    let W (y : E n) := ((ℝ ∙ N y)ᗮ).starProjection (graphLeft n 1 a)
    let F (y : E n) := T y (N y)
    let V (y : E n) := ((ℝ ∙ F y)ᗮ).starProjection (T y (W y))
    F x ≠ 0 ∧ ContDiffAt ℝ ∞ V x ∧ (V x = 0 ↔ x = Q.symm a ∨ x = Q.symm (-a)) ∧
      (V x = 0 → Function.Injective (fderiv ℝ V x)) := by
  classical
  intro N W F V
  let A := graphLeft n 1 a
  let H (y : E n) := T y (W y)
  let c (y : E n) := inner ℝ (F y) (H y) / ‖F y‖^2
  let U (y : E n) := W y - c y • N y
  have hunit (y : E n) : ‖N y‖ = 1 := stableNormalBubble_unit Q e he y
  have hn : N x ≠ 0 := by
    intro hz
    simpa only [hz,norm_zero,zero_ne_one] using hunit x
  have hFne : F x ≠ 0 := fun hz ↦ hn (hinj (hz.trans (map_zero _).symm))
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hN : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hW : ContDiff ℝ ∞ W := stableNormalBubble_projection_smooth Q e he a
  have hF : ContDiffAt ℝ ∞ F x := hT.clm_apply hN.contDiffAt
  have hH : ContDiffAt ℝ ∞ H x := hT.clm_apply hW.contDiffAt
  have hc : ContDiffAt ℝ ∞ c x := (hF.inner ℝ hH).div (hF.norm_sq ℝ)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hFne))
  have hU : ContDiffAt ℝ ∞ U x := hW.contDiffAt.sub (hc.smul hN.contDiffAt)
  have hV (y : E n) : V y = T y (U y) := by
    change ((ℝ ∙ F y)ᗮ).starProjection (H y) = T y (W y - c y • N y)
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,
      map_sub,map_smul] <;> rfl
  have hVs : ContDiffAt ℝ ∞ V x := by
    rw [funext hV]
    exact hT.clm_apply hU
  have horth (y : E n) : inner ℝ (N y) (W y) = 0 := by
    change inner ℝ (N y) (((ℝ ∙ N y)ᗮ).starProjection A) = 0
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ (hunit y),
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit]
    ring
  have hVW : V x = 0 ↔ W x = 0 := by
    rw [hV, ← map_zero (T x), hinj.eq_iff]
    constructor
    · intro h
      have hw : W x = c x • N x := sub_eq_zero.mp h
      have hh := horth x
      rw [hw,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit] at hh
      have hcx : c x = 0 := by simpa using hh
      simpa [hcx] using hw
    · intro hw
      simp [U,c,H,hw]
  have hmodel := stableNormalBubble_projection_two_regular_zeros Q e he a ha
  refine ⟨hFne,hVs,hVW.trans (hmodel.1 x),?_⟩
  intro hz
  have hw := hVW.mp hz
  have hu : U x = 0 := hinj (((hV x).symm.trans hz).trans (map_zero _).symm)
  have hcx : c x = 0 := by simp [c,H,hw]
  have hwder : Function.Injective (fderiv ℝ W x) := hmodel.2 x hw
  have dN := (hN.differentiable (by simp)).differentiableAt (x := x)
  have dW := (hW.differentiable (by simp)).differentiableAt (x := x)
  have dT := hT.differentiableAt (by simp)
  have dU := hU.differentiableAt (by simp)
  have dc := hc.differentiableAt (by simp)
  have hVU : fderiv ℝ V x = (T x).comp (fderiv ℝ U x) := by
    rw [funext hV,fderiv_clm_apply dT dU,hu,map_zero,add_zero]
  have hUW : fderiv ℝ U x = fderiv ℝ W x - (fderiv ℝ c x).smulRight (N x) := by
    rw [show U = W - c • N from funext (fun _ ↦ rfl)]
    have hh := (dW.hasFDerivAt.sub (dc.hasFDerivAt.smul dN.hasFDerivAt)).fderiv
    simpa only [hcx,zero_smul,zero_add] using hh
  have htan (v : E n) : inner ℝ (N x) (fderiv ℝ W x v) = 0 := by
    have dh := (dN.hasFDerivAt.inner ℝ dW.hasFDerivAt).fderiv
    rw [funext horth,fderiv_const_apply] at dh
    have hv := DFunLike.congr_fun dh.symm v
    change fderivInnerCLM ℝ (N x,W x) (fderiv ℝ N x v,fderiv ℝ W x v) = 0 at hv
    simpa only [fderivInnerCLM_apply,hw,inner_zero_right,add_zero] using hv
  change Function.Injective (fderiv ℝ V x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ V x v = 0 at hv
  rw [hVU] at hv
  have hzU : fderiv ℝ U x v = 0 := hinj (hv.trans (map_zero _).symm)
  rw [hUW] at hzU
  have heq : fderiv ℝ W x v = fderiv ℝ c x v • N x := sub_eq_zero.mp hzU
  have hperp := htan v
  rw [heq,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit] at hperp
  have hc' : fderiv ℝ c x v = 0 := by simpa using hperp
  exact hwder ((by simpa [hc'] using heq : fderiv ℝ W x v = 0).trans (map_zero _).symm)

private def stableNormalColumnShear {n : ℕ} (A : E n →ₗ[ℝ] E 1) :
    E n × E 1 →ₗ[ℝ] E n × E 1 :=
  (LinearMap.fst ℝ (E n) (E 1)).prod ((LinearMap.snd ℝ (E n) (E 1)) +
    A.comp (LinearMap.fst ℝ (E n) (E 1)))

private theorem stableNormalColumnShear_det {n : ℕ} (A : E n →ₗ[ℝ] E 1) :
    (stableNormalColumnShear A).det = 1 := by
  let L := stableNormalColumnShear A
  let D := (LinearMap.id : E n →ₗ[ℝ] E n).prodMap
    ((2:ℝ) • (LinearMap.id : E 1 →ₗ[ℝ] E 1))
  have hi : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,t⟩ h
    have hv : v = 0 := congrArg Prod.fst h
    have ht : t + A v = 0 := congrArg Prod.snd h
    refine Prod.ext hv ?_
    change t = 0
    simpa only [hv,map_zero,add_zero] using ht
  have hn : L.det ≠ 0 := fun hz ↦ LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz hi
  have hd : D.det ≠ 0 := by
    change ((LinearMap.id : E n →ₗ[ℝ] E n).prodMap
      ((2:ℝ) • (LinearMap.id : E 1 →ₗ[ℝ] E 1))).det ≠ 0
    rw [LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id]
    simp
  have hscale : D.comp L = L.comp (L.comp D) := by
    apply LinearMap.ext
    rintro ⟨v,t⟩
    refine Prod.ext ?_ ?_
    · rfl
    change (2:ℝ) • (t + A v) = (2:ℝ) • t + A v + A v
    simp only [smul_add,two_smul,add_assoc]
  have h := congrArg LinearMap.det hscale
  simp only [LinearMap.det_comp] at h
  have hh : D.det * L.det = D.det * (L.det * L.det) := h.trans (by ring)
  have hprod := mul_left_cancel₀ hd hh
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using hprod.symm

open scoped ContDiff in
set_option maxHeartbeats 1400000 in
/-- Subtracting any multiple of the moving first column that vanishes at a
pole preserves the full augmented determinant there. This applies to the
orthogonalization coefficient in an arbitrary varying normal frame. -/
theorem stableNormalBubble_poleDet_column_correction {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖=1) (a x : E n) (c : E n → ℝ)
    (hc : DifferentiableAt ℝ c x) (hcx : c x=0) :
    let N := stableNormalBubble Q e
    let W (y : E n) := ((ℝ ∙ N y)ᗮ).starProjection (graphLeft n 1 a)
    let C := (graphConcat n 1).symm
    let U (y : E n) := C (W y - c y • N y)
    LinearMap.det ((fderiv ℝ U x).toLinearMap.coprod
      ((innerSL ℝ e).smulRight (C (N x))).toLinearMap) = stableNormalBubblePoleDet Q e a x := by
  intro N W C U
  let d := fderiv ℝ c x
  let T := (-d.smulRight e).toLinearMap
  let D := (fderiv ℝ (C ∘ W) x).toLinearMap.coprod
    ((innerSL ℝ e).smulRight (C (N x))).toLinearMap
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hn : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hw : ContDiff ℝ ∞ W := stableNormalBubble_projection_smooth Q e he a
  have dN := (hn.differentiable (by simp)).differentiableAt (x := x)
  have dW := (hw.differentiable (by simp)).differentiableAt (x := x)
  have hU : fderiv ℝ U x = C.toContinuousLinearMap.comp
      (fderiv ℝ W x - d.smulRight (N x)) := by
    rw [show U = C.toContinuousLinearMap ∘ (W - c • N) from funext (fun _ ↦ rfl)]
    dsimp only [d]
    have hh := (C.toContinuousLinearMap.hasFDerivAt.comp x
      (dW.hasFDerivAt.sub (hc.hasFDerivAt.smul dN.hasFDerivAt))).fderiv
    simpa only [hcx,zero_smul,zero_add] using hh
  have hC : fderiv ℝ (C ∘ W) x = C.toContinuousLinearMap.comp (fderiv ℝ W x) := by
    exact (C.toContinuousLinearMap.hasFDerivAt.comp x dW.hasFDerivAt).fderiv
  have hcol (v : E n) (t : E 1) : inner ℝ e (t + T v) = inner ℝ e t - d v := by
    change inner ℝ e (t + -(d v • e)) = _
    rw [inner_add_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  have hmap : (fderiv ℝ U x).toLinearMap.coprod
      ((innerSL ℝ e).smulRight (C (N x))).toLinearMap = D.comp (stableNormalColumnShear T) := by
    apply LinearMap.ext
    rintro ⟨v,t⟩
    change fderiv ℝ U x v + inner ℝ e t • C (N x) =
      fderiv ℝ (C ∘ W) x v + inner ℝ e (t + T v) • C (N x)
    rw [hU,hC,hcol]
    change C (fderiv ℝ W x v - d v • N x) + inner ℝ e t • C (N x) =
      C (fderiv ℝ W x v) + (inner ℝ e t - d v) • C (N x)
    rw [map_sub,map_smul,sub_smul]
    exact sub_add_eq_add_sub _ _ _ |>.trans (by rw [add_sub_assoc])
  rw [hmap,LinearMap.det_comp,stableNormalColumnShear_det,mul_one] <;> rfl

open scoped ContDiff in
/-- Pulling the *actual* perpendicular projection back through the varying
normal frame leaves the signed pole determinant unchanged. The recovered
coordinates are smooth even if the frame has no ambient inverse. -/
theorem stableNormalBubble_varying_frame_pole_determinant {n k : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖ = 1) (a : E n) (ha : ‖a‖ = 1)
    (T : E n → E (n+1) →L[ℝ] E k) (x : E n)
    (hT : ContDiffAt ℝ ∞ T x) (hinj : Function.Injective (T x))
    (hx : x = Q.symm a ∨ x = Q.symm (-a)) :
    let N := stableNormalBubble Q e
    let W (y : E n) := ((ℝ ∙ N y)ᗮ).starProjection (graphLeft n 1 a)
    let F (y : E n) := T y (N y)
    let V (y : E n) := ((ℝ ∙ F y)ᗮ).starProjection (T y (W y))
    let C := (graphConcat n 1).symm
    ∃ U : E n → E (n+1), (∀ y, T y (U y) = V y) ∧ ContDiffAt ℝ ∞ U x ∧ U x = 0 ∧
      fderiv ℝ V x = (T x).comp (fderiv ℝ U x) ∧
      LinearMap.det ((fderiv ℝ (C ∘ U) x).toLinearMap.coprod
        ((innerSL ℝ e).smulRight (C (N x))).toLinearMap) = stableNormalBubblePoleDet Q e a x := by
  intro N W F V C
  let H (y : E n) := T y (W y)
  let c (y : E n) := inner ℝ (F y) (H y) / ‖F y‖^2
  let U (y : E n) := W y - c y • N y
  have hFne := (stableNormalBubble_projection_in_varying_frame Q e he a ha T x hT hinj).1
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hn : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hw : ContDiff ℝ ∞ W := stableNormalBubble_projection_smooth Q e he a
  have hF : ContDiffAt ℝ ∞ F x := hT.clm_apply hn.contDiffAt
  have hH : ContDiffAt ℝ ∞ H x := hT.clm_apply hw.contDiffAt
  have hc : ContDiffAt ℝ ∞ c x := (hF.inner ℝ hH).div (hF.norm_sq ℝ)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hFne))
  have hU : ContDiffAt ℝ ∞ U x := hw.contDiffAt.sub (hc.smul hn.contDiffAt)
  have hWx : W x = 0 := ((stableNormalBubble_projection_two_regular_zeros Q e he a ha).1 x).mpr hx
  have hcx : c x = 0 := by simp [c,H,hWx]
  have hUx : U x = 0 := by simp [U,hWx,hcx]
  have hUV (y : E n) : T y (U y) = V y := by
    change T y (W y - c y • N y) = ((ℝ ∙ F y)ᗮ).starProjection (H y)
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,
      map_sub,map_smul] <;> rfl
  refine ⟨U,hUV,hU,hUx,?_,stableNormalBubble_poleDet_column_correction Q e he a x c
    (hc.differentiableAt (by simp)) hcx⟩
  rw [← funext hUV,fderiv_clm_apply (hT.differentiableAt (by simp))
    (hU.differentiableAt (by simp)),hUx,map_zero,add_zero]

open Filter Function Set Topology Manifold GlobalEmbedding.Paper in
open scoped ContDiff in
/-- Insert the disk pair inside an arbitrary neighborhood of a nonzero normal
value of the actual immersion. Both global columns are smooth sections of
the stabilized normal bundle. Perpendicular projection of the second column
has exactly the old zeros and the two new chart poles. -/
theorem exists_stableNormalBubble_disk_columns {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (f s : M → E (2*n)) (hf : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n)) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n)) f x))
    (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n)) ∞ s)
    (hν : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,E n)) f x)
    (p : M) (hp : s p ≠ 0) (O : Set M) (hO : O ∈ 𝓝 p)
    (Q : E n ≃ₗᵢ[ℝ] E n) (e : E 1) (he : ‖e‖=1) :
    let ν := normalSpace (I := 𝓘(ℝ,E n)) f
    let C := (graphConcat (2*n) 1).symm
    ∃ (F S : M → E (2*n+1)) (K : Set M) (u v : M),
      IsCompact K ∧ K ⊆ O ∧ u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ s u ≠ 0 ∧ s v ≠ 0 ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ F ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ S ∧
      (∀ x, F x ≠ 0 ∧ (C (F x)).1 ∈ ν x ∧ (C (S x)).1 ∈ ν x) ∧
      (∀ x ∉ K, F x = graphRight (2*n) 1 e ∧ S x = graphLeft (2*n) 1 (s x)) ∧
      ∀ x, ((ℝ ∙ F x)ᗮ).starProjection (S x) = 0 ↔ s x = 0 ∨ x=u ∨ x=v := by
  classical
  intro ν C
  let I := 𝓘(ℝ,E n)
  let m := 2*n
  let P (x : M) := (ν x).starProjection
  have hP : ContMDiff I 𝓘(ℝ,E m →L[ℝ] E m) ∞ P := smooth_immersion_normal_projection f hf hi
  have hrank := immersion_normal_rank (I := I) f p (hi p)
  have hn : Module.finrank ℝ (ν p) = n := by
    change Module.finrank ℝ (ν p) = 2*n - Module.finrank ℝ (E n) at hrank
    rw [finrank_euclideanSpace_fin] at hrank
    omega
  let J := ((stdOrthonormalBasis ℝ (ν p)).reindex (finCongr hn)).repr.symm
  let A := (ν p).subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap
  let c := ‖s p‖
  have hc : 0<c := norm_pos_iff.mpr hp
  let h : ν p := ⟨s p,hν p⟩
  let a := J.symm (c⁻¹ • h)
  have ha : ‖a‖=1 := by
    change ‖J.symm (c⁻¹ • h)‖ = 1
    rw [J.symm.norm_map,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have ha0 : a ≠ 0 := by intro hz; simpa [hz] using ha
  have hsp : c • A a = s p := by
    change (↑(c • J (J.symm (c⁻¹ • h))) : E m) = _
    rw [J.apply_symm_apply,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  obtain ⟨g,K₀,hg,hgν,hK₀,hK₀O,hoff,hgs,_,hflat⟩ :=
    exists_flattened_normal_section f hf hi s hs hν p hp O hO
  let U := {x : M | Bijective (planeProjection (ν p) (ν x)) ∧ g x = P x (s p)} ∩
    {x : M | s x ≠ 0} ∩ O
  have hU : U ∈ 𝓝 p := Filter.inter_mem (Filter.inter_mem hflat
    ((isOpen_ne_fun hs.continuous continuous_const).mem_nhds hp)) hO
  let N := stableNormalBubble Q e
  let B (y : E n) := ((ℝ ∙ N y)ᗮ).starProjection (graphLeft n 1 a)
  let E₀ := graphRight n 1 e
  let A₀ := graphLeft n 1 a
  let H (y : E n) := (N y - E₀,c • (B y - A₀))
  have hb := stableNormalBubbleCoordinates_smooth Q
  have hN : ContDiff ℝ ∞ N := (graphConcat n 1).toContinuousLinearMap.contDiff.comp
    (hb.fst.prodMk (hb.snd.smul contDiff_const))
  have hB : ContDiff ℝ ∞ B := stableNormalBubble_projection_smooth Q e he a
  have hHs : ContDiff ℝ ∞ H := (hN.sub contDiff_const).prodMk
    ((show ContDiff ℝ ∞ (fun _ : E n ↦ c) from contDiff_const).smul
      (hB.sub (show ContDiff ℝ ∞ (fun _ : E n ↦ A₀) from contDiff_const)))
  have hperp : inner ℝ E₀ A₀ = 0 := by
    change inner ℝ (graphConcat n 1 (0,e)) (graphConcat n 1 (a,0)) = 0
    simp [graphConcat_inner]
  have hHz (y : E n) (hy : 3 ≤ ‖y‖) : H y = 0 := by
    have hn' : N y = E₀ := by
      change graphConcat n 1 (_, _ • e) = graphConcat n 1 (0,e)
      rw [stableNormalBubbleCoordinates_exterior Q hy]
      simp
    have hB' : B y = A₀ := by
      change ((ℝ ∙ N y)ᗮ).starProjection A₀ = A₀
      have hNy : ‖N y‖ = 1 := stableNormalBubble_unit Q e he y
      rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ
        hNy,hn',hperp,zero_smul,sub_zero]
    simp [H,hn',hB']
  let φ := extChartAt I p
  obtain ⟨r,K,h,hR,hK,hKU,hKsrc,hhs,hOff,hchart,hpole⟩ :=
    exists_smooth_disk_insertion_chart p U hU H hHs hHz
  let d (x : M) := r⁻¹ • (φ x - φ p)
  let l (y : E n) := φ.symm (φ p + r • y)
  let C₀ := (graphConcat n 1).symm
  let T (x : M) : E (n+1) →L[ℝ] E (m+1) := (graphConcat m 1).toContinuousLinearMap.comp
    (((P x).comp A).prodMap (ContinuousLinearMap.id ℝ (E 1)) |>.comp C₀.toContinuousLinearMap)
  have hTs (z : M → E (n+1)) (hz : ContMDiff I 𝓘(ℝ,E (n+1)) ∞ z) :
      ContMDiff I 𝓘(ℝ,E (m+1)) ∞ (fun x ↦ T x (z x)) := by
    let h0 := C₀.toContinuousLinearMap.contMDiff.comp hz
    have hx := (ContinuousLinearMap.fst ℝ (E n) (E 1)).contMDiff.comp h0
    have ht := (ContinuousLinearMap.snd ℝ (E n) (E 1)).contMDiff.comp h0
    exact (graphConcat m 1).toContinuousLinearMap.contMDiff.comp
      ((hP.clm_apply (A.contMDiff.comp hx)).prodMk_space ht)
  have hTin (x : M) (hx : x ∈ K) : Injective (T x) := by
    intro y z hyz
    have heq := (graphConcat m 1).injective hyz
    apply C₀.injective
    refine Prod.ext ?_ ?_
    · apply J.injective
      apply (hKU hx).1.1.1.1
      exact Subtype.ext (congrArg Prod.fst heq)
    · exact congrArg (fun w : E m × E 1 ↦ w.2) heq
  have hTν (x : M) (w : E (n+1)) : (C (T x w)).1 ∈ ν x := by
    change ((graphConcat m 1).symm (graphConcat m 1 _)).1 ∈ ν x
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ((ν x).orthogonalProjectionOnto _).property
  let b₀ := graphRight m 1 e
  let t₀ (x : M) := graphLeft m 1 (g x)
  let F (x : M) := b₀ + T x (h x).1
  let S (x : M) := t₀ x + T x (h x).2
  have hFs : ContMDiff I 𝓘(ℝ,E (m+1)) ∞ F := contMDiff_const.add
    (hTs _ ((ContinuousLinearMap.fst ℝ _ _).contMDiff.comp hhs))
  have hSs : ContMDiff I 𝓘(ℝ,E (m+1)) ∞ S :=
    ((graphLeft m 1).toContinuousLinearMap.contMDiff.comp hg).add
      (hTs _ ((ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hhs))
  have hcb : C b₀ = (0,e) := (graphConcat m 1).symm_apply_apply _
  have hct (x : M) : C (t₀ x) = (g x,0) := (graphConcat m 1).symm_apply_apply _
  have hTb (x : M) : T x E₀ = b₀ := by
    change graphConcat m 1 (_,_) = graphConcat m 1 (0,e)
    simp [C₀,E₀,graphRight_apply]
  have hTa (x : M) (hx : x ∈ K) : T x (c • A₀) = t₀ x := by
    have ha₀ : C₀ A₀ = (a,0) := (graphConcat n 1).symm_apply_apply _
    have hca : C₀ (c • A₀) = (c • a,0) := by rw [map_smul,ha₀]; simp
    change graphConcat m 1 (P x (A (C₀ (c • A₀)).1),(C₀ (c • A₀)).2) =
      graphConcat m 1 (g x,0)
    rw [hca]
    change graphConcat m 1 (P x (A (c • a)),0) = _
    rw [map_smul,hsp,(hKU hx).1.1.2]
  have hin (x : M) (hx : x ∈ K) :
      F x = T x (N (d x)) ∧ S x = c • T x (B (d x)) := by
    have hh : h x = H (d x) := hchart x (hKsrc hx)
    constructor
    · change b₀ + T x (h x).1 = _
      rw [hh,← hTb x]
      change T x E₀ + T x (N (d x) - E₀) = _
      rw [map_sub,add_sub_cancel]
    · change t₀ x + T x (h x).2 = _
      rw [hh,← hTa x hx]
      change T x (c • A₀) + T x (c • (B (d x) - A₀)) = _
      rw [← map_add,← smul_add,add_sub_cancel,map_smul]
  have hout (x : M) (hx : x ∉ K) : F x = b₀ ∧ S x = t₀ x := by
    have hh : h x = 0 := hOff hx
    simp [F,S,hh]
  have hpn (y : E n) (hy : ‖y‖ ≤ 3) : l y ∈ K ∧ φ (l y) = φ p + r • y :=
    hpole y hy
  have hdin (y : E n) (hy : ‖y‖ ≤ 3) : d (l y) = y := by
    change r⁻¹ • (φ (l y) - φ p) = y
    rw [(hpn y hy).2,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  have hdl (x : M) (hx : x ∈ φ.source) : l (d x) = x := by
    change φ.symm (φ p + r • (r⁻¹ • (φ x - φ p))) = x
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,add_sub_cancel,φ.left_inv hx]
  let u := Q.symm a
  let v := Q.symm (-a)
  have hu : ‖u‖ ≤ 3 := by rw [show ‖u‖=‖a‖ from Q.symm.norm_map _,ha]; norm_num
  have hv : ‖v‖ ≤ 3 := by rw [show ‖v‖=‖-a‖ from Q.symm.norm_map _,norm_neg,ha]; norm_num
  have huK := (hpn u hu).1
  have hvK := (hpn v hv).1
  have huv : l u ≠ l v := by
    intro heq
    have hUV : u=v := (hdin u hu).symm.trans ((congrArg d heq).trans (hdin v hv))
    have hne : a = -a := Q.symm.injective hUV
    have hdouble : (2:ℝ) • a = 0 := by
      rw [two_smul]
      exact (congrArg (fun t ↦ a + t) hne).trans (add_neg_cancel a)
    exact ha0 ((smul_eq_zero.mp hdouble).resolve_left (by norm_num))
  have he0 : e ≠ 0 := by intro hz; simpa [hz] using he
  have hb0 : b₀ ≠ 0 := fun h ↦ he0 ((graphRight m 1).injective (h.trans (map_zero _).symm))
  refine ⟨F,S,K₀ ∪ K,l u,l v,hK₀.union hK,union_subset hK₀O (fun x hx ↦ (hKU hx).2),
    Or.inr huK,Or.inr hvK,huv,(hKU huK).1.2,(hKU hvK).1.2,hFs,hSs,?_,?_,?_⟩
  · intro x
    refine ⟨?_,?_,?_⟩
    · by_cases hx : x ∈ K
      · rw [(hin x hx).1]
        exact (stableNormalBubble_projection_in_varying_frame Q e he a ha (fun _ ↦ T x)
          (d x) contDiffAt_const (hTin x hx)).1
      · rw [(hout x hx).1]
        exact hb0
    · change (C (b₀ + T x (h x).1)).1 ∈ ν x
      rw [map_add,hcb,Prod.fst_add,zero_add]
      exact hTν _ _
    · change (C (t₀ x + T x (h x).2)).1 ∈ ν x
      rw [map_add,hct,Prod.fst_add]
      exact (ν x).add_mem (hgν x) (hTν _ _)
  · intro x hx
    have hk : x ∉ K := fun h ↦ hx (Or.inr h)
    have hk' : x ∉ K₀ := fun h ↦ hx (Or.inl h)
    exact ⟨(hout x hk).1,((hout x hk).2).trans (congrArg (graphLeft m 1) (hoff hk'))⟩
  · intro x
    by_cases hx : x ∈ K
    · have hz := (stableNormalBubble_projection_in_varying_frame Q e he a ha (fun _ ↦ T x)
          (d x) contDiffAt_const (hTin x hx)).2.2.1
      rw [(hin x hx).1,(hin x hx).2,map_smul,smul_eq_zero]
      have hdv (y : E n) (hy : ‖y‖ ≤ 3) : d x = y ↔ x = l y :=
        ⟨fun heq ↦ (hdl x (hKsrc hx)).symm.trans (congrArg l heq),
         fun heq ↦ (congrArg d heq).trans (hdin y hy)⟩
      have hsx : s x ≠ 0 := (hKU hx).1.2
      change ((ℝ ∙ T x (N (d x)))ᗮ).starProjection (T x (B (d x))) = 0 ↔
        d x = u ∨ d x = v at hz
      simp only [hc.ne',false_or,hsx,hz,hdv u hu,hdv v hv]
    · rw [(hout x hx).1,(hout x hx).2]
      have heq : inner ℝ b₀ (t₀ x) = 0 := by
        change inner ℝ (graphConcat m 1 (0,e)) (graphConcat m 1 (g x,0)) = 0
        simp [graphConcat_inner]
      have hu' : x ≠ l u := fun h ↦ hx (h ▸ huK)
      have hv' : x ≠ l v := fun h ↦ hx (h ▸ hvK)
      rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ
        ((graphRight m 1).norm_map e |>.trans he),heq,zero_smul,sub_zero]
      change graphLeft m 1 (g x) = 0 ↔ _
      rw [← map_zero (graphLeft m 1), (graphLeft m 1).injective.eq_iff, hgs]
      simp only [hu',hv',or_false]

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
      have estimate := close hz
      change ‖A.symm (f (p+z.1)) - A.symm (f p) - z.1‖ ≤ 1/2*‖z.1‖ at estimate
      simpa only [zero,map_zero,sub_zero] using estimate
    intro van
    have van' : z.1 + t.1 • (A.symm (f (p+z.1)) - z.1) = 0 := A.injective (van.trans A.map_zero.symm)
    let w := t.1 • (A.symm (f (p+z.1)) - z.1)
    have neg : z.1 = -w := calc
      z.1 = z.1 + w - w := (add_sub_cancel_right _ _).symm
      _ = 0 - w := congrArg (fun v => v - w) van'
      _ = -w := zero_sub _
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
  let J : L.Homotopy F := {
    toContinuousMap := H
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  refine ⟨r,rpos,L,F,?_,?_,⟨J⟩⟩
  · intro z
    change A (z.1 + (0:ℝ) • (A.symm (f (p+z.1)) - z.1)) = A z.1
    simp
  · intro z
    change A (z.1 + (1:ℝ) • (A.symm (f (p+z.1)) - z.1)) = f (p+z.1)
    rw [one_smul,add_comm,sub_add_cancel,A.apply_symm_apply]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open scoped Topology

/-- The boundary sphere in axial and transverse coordinates of a tube. -/
abbrev normalTubeSphere (r : ℕ) := {p : ℝ × E r // p.1^2 + ‖p.2‖^2 = 1}

private def normalNeckScale (u : ℝ) : ℝ := Real.sqrt (|u|/(1+|u|))

private theorem normalNeckScale_sq (u : ℝ) : (normalNeckScale u)^2 = |u|/(1+|u|) :=
  Real.sq_sqrt (by positivity)

private theorem normalNeckScale_mem (u : ℝ) : normalNeckScale u ∈ Icc (0:ℝ) 1 := by
  have q : |u|/(1+|u|) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨Real.sqrt_nonneg _,by nlinarith [normalNeckScale_sq u]⟩

/-- At time one the equator collapses to the center and each hemisphere
wraps a full sphere about its own zero. The formula uses no section data. -/
def normalTubePinch {r : ℕ} (t : ℝ) (p : ℝ × E r) : ℝ × E r :=
  (p.1, (1-t+t*normalNeckScale p.1) • p.2)

private theorem normalTubePinch_continuous {r : ℕ} :
    Continuous (fun z : ℝ × (ℝ × E r) => normalTubePinch z.1 z.2) := by
  have hs : Continuous normalNeckScale :=
    Real.continuous_sqrt.comp (continuous_abs.div (continuous_const.add continuous_abs)
      fun x => (show (0:ℝ) < 1+|x| by positivity).ne')
  unfold normalTubePinch
  fun_prop

theorem normalTubePinch_stays_in_disk {r : ℕ} (t : Icc (0:ℝ) 1) (p : normalTubeSphere r) :
    (normalTubePinch t.1 p.1).1^2 + ‖(normalTubePinch t.1 p.1).2‖^2 ≤ 1 := by
  have hv := normalNeckScale_mem p.1.1
  let c := 1-t.1+t.1*normalNeckScale p.1.1
  have cp : 0 ≤ c := add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 hv.1)
  have cb : c ≤ 1 := by
    dsimp [c]
    linarith [mul_le_of_le_one_right t.2.1 hv.2]
  have cs : c^2 ≤ 1 := by nlinarith [mul_nonneg cp (sub_nonneg.mpr cb)]
  have h : c^2 * ‖p.1.2‖^2 ≤ ‖p.1.2‖^2 := mul_le_of_le_one_left (sq_nonneg _) cs
  change p.1.1^2 + ‖c • p.1.2‖^2 ≤ 1
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith [p.2]

/-- No point of the deforming surface meets either marked zero. -/
theorem normalTubePinch_avoids_centers {r : ℕ} (t : Icc (0:ℝ) 1) (p : normalTubeSphere r) :
    normalTubePinch t.1 p.1 ≠ ((-1/2:ℝ),0) ∧ normalTubePinch t.1 p.1 ≠ ((1/2:ℝ),0) := by
  have avoid (d : ℝ) (hd : d^2 = 1/4) : normalTubePinch t.1 p.1 ≠ (d,0) := by
    intro eq
    have hx := congrArg Prod.fst eq
    change p.1.1 = d at hx
    have hne : d ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
    have hs : 0 < normalNeckScale d :=
      Real.sqrt_pos.2 (div_pos (abs_pos.mpr hne) (by positivity))
    have coeff : 0 < 1-t.1 + t.1*normalNeckScale d := by
      by_cases h : t.1 = 0
      · simp [h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2)
          (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h)) hs)
    have hy := congrArg Prod.snd eq
    change (1-t.1+t.1*normalNeckScale p.1.1) • p.1.2 = 0 at hy
    rw [hx] at hy
    have hv := (smul_eq_zero.mp hy).resolve_left coeff.ne'
    have circle := p.2
    rw [hx,hv,norm_zero] at circle
    nlinarith
  exact ⟨avoid _ (by norm_num), avoid _ (by norm_num)⟩

/-- This is the equation of the right half-radius sphere for positive axial
coordinate and of the left half-radius sphere for negative axial coordinate. -/
theorem normalTubePinch_paired_spheres {r : ℕ} (p : normalTubeSphere r) :
    (|p.1.1|-1/2)^2 + ‖(normalTubePinch 1 p.1).2‖^2 = 1/4 := by
  have hv : ‖p.1.2‖^2 = (1-|p.1.1|)*(1+|p.1.1|) := by
    nlinarith [p.2,sq_abs p.1.1]
  simp only [normalTubePinch, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs,normalNeckScale_sq,hv]
  field_simp [(show (0:ℝ) < 1+|p.1.1| by positivity).ne'] <;> ring

theorem normalTubePinch_neck {r : ℕ} (v : E r) : normalTubePinch 1 (0,v) = 0 := by
  simp [normalTubePinch,normalNeckScale]

/-- The outer trace and the pinched pair of small-sphere traces are
homotopic in the punctured target for every section with just the two
specified possible zeros inside this disk. Zeros outside the disk are free. -/
theorem normalTubeTrace_pinchHomotopy {r q : ℕ} (f : ℝ × E r → E q) (hc : Continuous f)
    (zeros : ∀ z : ℝ × E r, z.1^2 + ‖z.2‖^2 ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0)) :
    ∃ B P : C(normalTubeSphere r, {v : E q // v ≠ 0}),
      (∀ z, (B z).1 = f z.1) ∧ (∀ z, (P z).1 = f (normalTubePinch 1 z.1)) ∧
        Nonempty (B.Homotopy P) := by
  have nz (t : Icc (0:ℝ) 1) (z : normalTubeSphere r) : f (normalTubePinch t.1 z.1) ≠ 0 := by
    intro h
    have no := normalTubePinch_avoids_centers t z
    exact (zeros _ (normalTubePinch_stays_in_disk t z) h).elim no.1 no.2
  let H : C(Icc (0:ℝ) 1 × normalTubeSphere r, {v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨f (normalTubePinch p.1.1 p.2.1), nz p.1 p.2⟩,
     (hc.comp (normalTubePinch_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
       (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  let B := H.comp ((ContinuousMap.const (normalTubeSphere r) (0 : Icc (0:ℝ) 1)).prodMk (ContinuousMap.id _))
  let P := H.comp ((ContinuousMap.const (normalTubeSphere r) (1 : Icc (0:ℝ) 1)).prodMk (ContinuousMap.id _))
  let J : B.Homotopy P := {
    toContinuousMap := H
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  refine ⟨B,P,?_,fun _ => rfl,⟨J⟩⟩
  intro z
  change f (normalTubePinch 0 z.1) = f z.1
  simp [normalTubePinch]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped ContDiff Topology

/-- Replace just the zeros in the disk. Zeros outside the collar are left
at their original points, including when they occur in the same component. -/
theorem smoothLocalDiskReplacement {n q : ℕ} {f : E n → E q} (hf : ContDiff ℝ ∞ f)
    (annulus : ∀ x : E n, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → f x ≠ 0)
    (trace : C(sphere (0 : E n) 1, {v : E q // v ≠ 0}))
    (read : ∀ z : sphere (0:E n) 1, (trace z).1 = f z.1)
    (b : {v : E q // v ≠ 0}) (H : (ContinuousMap.const _ b).Homotopy trace) :
    ∃ g : E n → E q, ContDiff ℝ ∞ g ∧ EqOn g f {x | 2 ≤ ‖x‖} ∧
      ∀ x, g x = 0 ↔ 2 ≤ ‖x‖ ∧ f x = 0 := by
  classical
  obtain ⟨fill,boundary,_⟩ := normalDiskExtension_of_nullhomotopy b _ H
  let joined := fun x : E n => if ‖x‖ ≤ 1 then (fill x).1 else f x
  have cont : Continuous joined := by
    apply continuous_if_le continuous_norm continuous_const
      (continuous_subtype_val.comp fill.continuous).continuousOn hf.continuous.continuousOn
    intro x hx
    let z : sphere (0:E n) 1 := ⟨x,by simpa only [mem_sphere,dist_zero_right] using hx⟩
    exact (congrArg Subtype.val (boundary z)).trans (read z)
  have nz (x : E n) (hx : ‖x‖ ≤ 2) : joined x ≠ 0 := by
    by_cases hin : ‖x‖ ≤ 1
    · simpa only [joined,if_pos hin] using (fill x).2
    · simpa only [joined,if_neg hin] using annulus x (le_of_not_ge hin) hx
  have agree : EqOn joined f {x | 1 < ‖x‖} := fun x hx => if_neg (not_le_of_gt hx)
  have closed : IsClosed {x : E n | 2 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have collar : {x : E n | 1 < ‖x‖} ∈ 𝓝ˢ {x : E n | 2 ≤ ‖x‖} := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    exact (isOpen_lt continuous_const continuous_norm).mem_nhds ((by norm_num : (1:ℝ)<2).trans_le hx)
  let ε := fun x : E n => max ‖joined x‖ (‖x‖ - 2)
  have εc : Continuous ε := cont.norm.max (continuous_norm.sub continuous_const)
  have εpos (x : E n) : 0 < ε x := by
    rcases le_or_gt ‖x‖ 2 with hx | hx
    · exact (norm_pos_iff.mpr (nz x hx)).trans_le (le_max_left _ _)
    · exact (sub_pos.mpr hx).trans_le (le_max_right _ _)
  obtain ⟨g,reg,close,same,_⟩ := cont.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) εc εpos
    closed collar (hf.contDiffOn.congr agree)
  have exterior : EqOn g f {x | 2 ≤ ‖x‖} := fun x hx => (same hx).trans (agree ((by norm_num : (1:ℝ)<2).trans_le hx))
  refine ⟨g,reg,exterior,?_⟩
  intro x
  by_cases hx : 2 ≤ ‖x‖
  · simp only [exterior hx,hx,true_and]
  · simp only [hx,false_and,iff_false]
    intro vanish
    have small := close x
    have hle : ‖x‖-2 ≤ ‖joined x‖ := (sub_nonpos.mpr (le_of_not_ge hx)).trans (norm_nonneg _)
    rw [vanish,dist_zero_left] at small
    exact (lt_irrefl _) (small.trans_le (max_eq_left hle).le)

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open scoped Topology

private theorem normalTubeFold_radius {r : ℕ} (t : Icc (0:ℝ) 1) (p : normalTubeSphere r) :
    0 ≤ 1 - ‖t.1 • p.1.2‖^2 := by
  have tc : t.1^2 ≤ 1 := by nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)]
  have hh : t.1^2 * ‖p.1.2‖^2 ≤ ‖p.1.2‖^2 := mul_le_of_le_one_left (sq_nonneg _) tc
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith [p.2,sq_nonneg p.1.1]

/-- A concrete contraction of the folded two caps. Its terminal value
retains the transverse coordinate and replaces the axial coordinate by
its absolute value. -/
def normalTubeFold {r : ℕ} (t : Icc (0:ℝ) 1) (p : normalTubeSphere r) : normalTubeSphere r :=
  ⟨(Real.sqrt (1-‖t.1 • p.1.2‖^2), t.1 • p.1.2), by
    rw [Real.sq_sqrt (normalTubeFold_radius t p)]
    ring⟩

private theorem normalTubeFold_continuous {r : ℕ} :
    Continuous (fun v : Icc (0:ℝ) 1 × normalTubeSphere r => normalTubeFold v.1 v.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun v : Icc (0:ℝ) 1 × normalTubeSphere r =>
    (Real.sqrt (1 - ‖v.1.1 • v.2.1.2‖^2), v.1.1 • v.2.1.2))
  fun_prop

/-- The two opposite linear models, glued with the common value at the
neck, contract in the punctured fiber for every invertible Jacobian.
On the left cap the axial coordinate is reflected; on the right cap the
original Jacobian is used. -/
theorem oppositeLinearTubeTrace_nullhomotopy {r q : ℕ} (A : (ℝ × E r) →L[ℝ] E q)
    (injective : Function.Injective A) :
    ∃ F : C(normalTubeSphere r, {v : E q // v ≠ 0}),
      (∀ z, (F z).1 = A (|z.1.1|-1/2, (normalTubePinch 1 z.1).2)) ∧
      ∃ b : {v : E q // v ≠ 0}, Nonempty ((ContinuousMap.const _ b).Homotopy F) := by
  let v := fun z : normalTubeSphere r => (|z.1.1|-1/2, (normalTubePinch 1 z.1).2)
  have vn (z : normalTubeSphere r) : v z ≠ 0 := by
    intro h
    have h₁ : |z.1.1|-1/2 = 0 := congrArg Prod.fst h
    have h₂ : (normalTubePinch 1 z.1).2 = 0 := congrArg Prod.snd h
    have sphere := normalTubePinch_paired_spheres z
    rw [h₁,h₂,norm_zero] at sphere
    norm_num at sphere
  have vc : Continuous v := by
    have hp : Continuous fun z : normalTubeSphere r => normalTubePinch 1 z.1 :=
      normalTubePinch_continuous.comp (continuous_const.prodMk continuous_subtype_val)
    exact ((continuous_abs.comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const).prodMk hp.snd
  let F : C(normalTubeSphere r, {w : E q // w ≠ 0}) :=
    ⟨fun z => ⟨A (v z),fun h => vn z (injective (h.trans A.map_zero.symm))⟩,
      (A.continuous.comp vc).subtype_mk _⟩
  let north : normalTubeSphere r := ⟨(1,0),by norm_num⟩
  let b := F north
  let H : C(Icc (0:ℝ) 1 × normalTubeSphere r, {w : E q // w ≠ 0}) :=
    ⟨fun p => F (normalTubeFold p.1 p.2), F.continuous.comp normalTubeFold_continuous⟩
  refine ⟨F,fun _ => rfl,b,⟨{toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_}⟩⟩
  · intro z
    change F (normalTubeFold 0 z) = F north
    apply congrArg F
    apply Subtype.ext
    simp [normalTubeFold,north]
  · intro z
    have hrad : 1 - ‖z.1.2‖^2 = z.1.1^2 := by linarith [z.2]
    change F (normalTubeFold 1 z) = F z
    apply Subtype.ext
    change A (v (normalTubeFold 1 z)) = A (v z)
    apply congrArg A
    simp [v,normalTubeFold,normalTubePinch,normalNeckScale,hrad,Real.sqrt_sq_eq_abs]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Matrix

/-- The determinant-one two-coordinate dilation is the product of six
shears on the named axes, independently of all untouched coordinates. -/
private theorem normalDiag_six_shears {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (c : ℝ) (nc : c ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n h c nc =
      Matrix.SpecialLinearGroup.transvection h c *
      Matrix.SpecialLinearGroup.transvection h.symm (-c⁻¹) *
      Matrix.SpecialLinearGroup.transvection h c *
      Matrix.SpecialLinearGroup.transvection h (-1) *
      Matrix.SpecialLinearGroup.transvection h.symm 1 *
      Matrix.SpecialLinearGroup.transvection h (-1) := by
  ext k l
  change (Matrix.diagonal (fun a => if a=i then c else if a=j then c⁻¹ else 1)) k l =
    (Matrix.transvection i j c * Matrix.transvection j i (-c⁻¹) *
     Matrix.transvection i j c * Matrix.transvection i j (-1) *
     Matrix.transvection j i 1 * Matrix.transvection i j (-1) : Matrix ι ι ℝ) k l
  rw [Matrix.diagonal_apply]
  have col (M : Matrix ι ι ℝ) (a b t : ι) (v : ℝ) :
      (M * Matrix.transvection a b v) k t =
        if t = b then M k b + v * M k a else M k t := by
    by_cases eq : t = b
    · subst t
      rw [if_pos rfl]
      exact Matrix.mul_transvection_apply_same a b k v M
    · rw [if_neg eq]
      exact Matrix.mul_transvection_apply_of_ne a b k t eq v M
  by_cases li : l = i <;> by_cases lj : l = j
  all_goals try subst l
  all_goals try contradiction
  all_goals simp only [col, *, ↓reduceIte]
  all_goals clear col
  all_goals simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  all_goals (try split_ifs) <;> first
    | solve | field_simp [nc] <;> ring
    | exfalso; grind only

/-- An explicit real-parameter path of determinant-one matrices from the
identity to any prescribed matrix. Each transvection coefficient varies
linearly, and the parameter is shared in all products. -/
theorem normalSpecialLinearPath {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (A : Matrix.SpecialLinearGroup ι ℝ) :
    ∃ p : ℝ → Matrix.SpecialLinearGroup ι ℝ,
      Continuous (fun t => (p t).1) ∧ p 0 = 1 ∧ p 1 = A := by
  let Reach := fun a : Matrix.SpecialLinearGroup ι ℝ =>
    ∃ p : ℝ → Matrix.SpecialLinearGroup ι ℝ, Continuous (fun t => (p t).1) ∧ p 0 = 1 ∧ p 1 = a
  have mult {a b} (ha : Reach a) (hb : Reach b) : Reach (a*b) := by
    obtain ⟨p,cp,p₀,p₁⟩ := ha
    obtain ⟨q,cq,q₀,q₁⟩ := hb
    exact ⟨fun t => p t * q t,cp.matrix_mul cq,by simp [p₀,q₀],by simp [p₁,q₁]⟩
  have shear {i j : ι} (h : i ≠ j) (c : ℝ) : Reach (Matrix.SpecialLinearGroup.transvection h c) := by
    refine ⟨fun t => Matrix.SpecialLinearGroup.transvection h (t*c),?_,by simp,by simp⟩
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    change Continuous fun t : ℝ => (1 : Matrix ι ι ℝ) k l + Matrix.single i j (t*c) k l
    by_cases hk : i=k <;> by_cases hl : j=l <;>
      simp [Matrix.single_apply,hk,hl,eq_comm] <;> fun_prop
  apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' Reach A
  · intro i j h c nc
    rw [normalDiag_six_shears h c nc]
    exact mult (mult (mult (mult (mult (shear h c) (shear h.symm _)) (shear h _))
      (shear h _)) (shear h.symm _)) (shear h _)
  · exact fun _ _ h c => shear h c
  · exact fun _ _ ha hb => mult ha hb

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Matrix

/-- Two real matrices with determinants of the same sign are joined through
invertibles. A positive scaling of a single coordinate matches determinants;
the remaining change is carried by the determinant-one shear path. -/
theorem normalEqualOrientationMatrixPath {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (i₀ : ι) (A B : Matrix ι ι ℝ) (nA : A.det ≠ 0) (nB : B.det ≠ 0)
    (orient : 0 < A.det/B.det) :
    ∃ p : ℝ → Matrix ι ι ℝ, Continuous p ∧ p 0 = B ∧ p 1 = A ∧
      ∀ t ∈ Icc (0:ℝ) 1, (p t).det ≠ 0 := by
  classical
  let c := A.det/B.det
  let D := fun t : ℝ => Matrix.diagonal (fun i : ι => if i=i₀ then 1-t+t*c else 1)
  have detD (t : ℝ) : (D t).det = 1-t+t*c := by simp [D,Matrix.det_diagonal]
  have cD : Continuous D := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    by_cases h : i=i₀ <;> simp [h] <;> fun_prop
  have D₀ : D 0 = 1 := by simp [D]
  let B' := D 1 * B
  have db : B'.det = A.det := by
    rw [show B' = D 1 * B from rfl,Matrix.det_mul,detD]
    simp [c,div_mul_cancel₀ _ nB]
  have unit : IsUnit B'.det := isUnit_iff_ne_zero.mpr (db.trans_ne nA)
  let S : Matrix.SpecialLinearGroup ι ℝ := ⟨A * B'⁻¹, by
    rw [Matrix.det_mul,mul_comm,← db]
    exact Matrix.det_nonsing_inv_mul_det B' unit⟩
  have hS : S.1 * B' = A := by
    change A * B'⁻¹ * B' = A
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul B' unit,Matrix.mul_one]
  obtain ⟨p,cp,p₀,p₁⟩ := normalSpecialLinearPath S
  refine ⟨fun t => (p t).1 * (D t * B), cp.matrix_mul (cD.matrix_mul continuous_const),?_,?_,?_⟩
  · simp [p₀,D₀]
  · change (p 1).1 * B' = A
    calc
      _ = S.1 * B' := congrArg (fun g : Matrix.SpecialLinearGroup ι ℝ => g.1 * B') p₁
      _ = A := hS
  · intro t ht
    rw [Matrix.det_mul,(p t).2,one_mul,Matrix.det_mul,detD]
    apply mul_ne_zero _ nB
    apply ne_of_gt
    by_cases z : t = 0
    · simp [z]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) orient)

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Matrix

/-- Homotopy between the actual punctured-fiber actions of linear
isomorphisms with matching determinant sign, in their Euclidean spaces. -/
theorem equalOrientationJacobianHomotopy {d : ℕ} [Nontrivial (Fin d)]
    (A B : E d ≃L[ℝ] E d)
    (orient : 0 < LinearMap.det A.toLinearMap / LinearMap.det B.toLinearMap) :
    ∃ H : C(Icc (0:ℝ) 1 × {z : E d // z ≠ 0}, {v : E d // v ≠ 0}),
      (∀ z, (H (0,z)).1 = B z.1) ∧ (∀ z, (H (1,z)).1 = A z.1) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let c : E d ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
  let mat := fun (L : E d ≃L[ℝ] E d) => LinearMap.toMatrix b b L.toLinearMap
  have det (L : E d ≃L[ℝ] E d) : (mat L).det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix b _
  have nn (L : E d ≃L[ℝ] E d) : (mat L).det ≠ 0 := (det L).trans_ne L.toLinearEquiv.isUnit_det'.ne_zero
  have hratio : 0 < (mat A).det / (mat B).det := by rwa [det,det]
  obtain ⟨P,hP,h₀,h₁,unit⟩ := normalEqualOrientationMatrixPath (Classical.arbitrary (Fin d))
    (mat A) (mat B) (nn A) (nn B) hratio
  have coord (L : E d ≃L[ℝ] E d) (v : E d) : (mat L).mulVec (c v) = c (L v) :=
    LinearMap.toMatrix_mulVec_repr b b L.toLinearMap v
  let h := fun p : Icc (0:ℝ) 1 × {z : E d // z ≠ 0} => c.symm ((P p.1.1).mulVec (c p.2.1))
  have hc : Continuous h := c.symm.continuous.comp
    ((hP.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
      (c.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hn (t : Icc (0:ℝ) 1) (z : {z : E d // z ≠ 0}) : h (t,z) ≠ 0 := by
    have hu := (P t.1).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (unit t t.2))
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    intro he
    have hz : (P t.1).mulVec (c z.1) = 0 :=
      c.symm.injective (he.trans c.symm.map_zero.symm)
    exact z.2 (c.injective ((inj (hz.trans (Matrix.mulVec_zero _).symm)).trans c.map_zero.symm))
  refine ⟨⟨fun p => ⟨h p,hn p.1 p.2⟩,hc.subtype_mk _⟩,?_,?_⟩
  · intro z
    change c.symm ((P 0).mulVec (c z.1)) = B z.1
    rw [h₀,coord,c.symm_apply_apply]
  · intro z
    change c.symm ((P 1).mulVec (c z.1)) = A z.1
    rw [h₁,coord,c.symm_apply_apply]

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open MeasureTheory Metric NormedSpace
open CriticalEmbedding.Installation.PulseRotation
open scoped ContDiff Topology

/-- A single unit vector avoids the antipodes of the directions of an
entire smooth curve. The cone over the curve has only two parameters. -/
private theorem normalCurve_omits_antipodes {q : ℕ} (hq : 2 < q)
    (g : ℝ → E q) (hg : ContDiff ℝ ∞ g) :
    ∃ w : E q, ‖w‖ = 1 ∧ ∀ t, w ≠ -normalize (g t) := by
  let e : E q ≃L[ℝ] (Fin q → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let cone := fun p : ℝ × ℝ => e (p.1 • g p.2)
  have smooth : ContDiff ℝ ∞ cone := e.toContinuousLinearMap.contDiff.comp
    (contDiff_fst.smul (hg.comp contDiff_snd))
  have dim : Module.finrank ℝ (ℝ × ℝ) < q := by simpa [Module.finrank_prod] using hq
  have missed : ∀ᵐ y : Fin q → ℝ, y ∉ cone '' univ :=
    compl_mem_ae_iff.mpr (GlobalEmbedding.Paper.avoidance_differentiable_image_null
      dim univ cone (smooth.differentiable (by simp)).differentiableOn)
  obtain ⟨y,hy⟩ := missed.exists
  let a := e.symm y
  have outside (t c : ℝ) : c • g t ≠ a := by
    intro h
    exact hy ⟨(c,t),mem_univ _,(congrArg e h).trans (e.apply_symm_apply y)⟩
  have an : a ≠ 0 := by intro h; exact outside 0 0 (by rw [h,zero_smul])
  refine ⟨normalize a,norm_normalize an,?_⟩
  intro t anti
  apply outside t (-‖a‖ * ‖g t‖⁻¹)
  calc
    _ = ‖a‖ • (-normalize (g t)) := by simp [NormedSpace.normalize,smul_smul]
    _ = ‖a‖ • normalize a := congrArg (fun v : E q => ‖a‖ • v) anti.symm
    _ = _ := norm_smul_normalize _

private theorem normalRotation_continuous {q : ℕ} {X : Type*} [TopologicalSpace X]
    {a b : X → E q} (ca : Continuous a) (cb : Continuous b)
    (good : ∀ t, 1 + inner ℝ (a t) (b t) ≠ 0) :
    Continuous (fun t => rotation (a t) (b t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc_at : ContinuousAt (fun p : E q × E q => rotation p.1 p.2) (a t,b t) :=
    (rotation_contDiffAt (n:=0) contDiffAt_fst contDiffAt_snd (good t)).continuousAt
  exact hc_at.comp (f := fun u : X => (a u,b u)) (x := t)
    (ca.continuousAt.prodMk cb.continuousAt)

private theorem antipode_excluded_by_half_error {q : ℕ} (u v : E q) (unit : ‖u‖ = 1)
    (near : dist v u < 1/2) : normalize v ≠ -u := by
  intro h
  have hs : v = ‖v‖ • (-u) :=
    (norm_smul_normalize v).symm.trans (congrArg (fun y : E q => ‖v‖ • y) h)
  have move : v-u = (-(‖v‖+1)) • u := by
    calc
      _ = ‖v‖ • (-u) - u := congrArg (fun y : E q => y - u) hs
      _ = _ := by module
  rw [dist_eq_norm,move,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ ‖v‖+1),unit,mul_one] at near
  linarith [norm_nonneg v]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Correct the basepoint of a free sphere homotopy by actual orthogonal
maps. A smooth near approximation of the basepoint curve supplies one
omitted antipode, even when the original homotopy is merely continuous. -/
theorem normalSphereHomotopy_fix_basepoint {q : ℕ} (hq : 2 < q)
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (x₀ : X)
    (f g : C(X, sphere (0:E q) 1)) (base : f x₀ = g x₀) (H : f.Homotopy g) :
    ∃ K : f.Homotopy g, ∀ t : Icc (0:ℝ) 1, K (t,x₀) = f x₀ := by
  classical
  let b : E q := (f x₀).1
  let a := fun t : ℝ => (H.extend (2*t-1/2) x₀).1
  have ac : Continuous a := continuous_subtype_val.comp
    ((continuous_eval_const x₀).comp (H.extend.continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)))
  have an (t : ℝ) : ‖a t‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using (H.extend (2*t-1/2) x₀).2
  have bnorm : ‖b‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using (f x₀).2
  have aL (t : ℝ) (ht : t < 1/4) : a t = b :=
    congrArg Subtype.val (H.extend_apply_of_le_zero (by linarith) x₀)
  have aR (t : ℝ) (ht : 3/4 < t) : a t = b :=
    congrArg Subtype.val ((H.extend_apply_of_one_le (by linarith) x₀).trans base.symm)
  let S : Set ℝ := {0,1}
  let U : Set ℝ := Iio (1/4) ∪ Ioi (3/4)
  have op : IsOpen U := isOpen_Iio.union isOpen_Ioi
  have cS : IsClosed S := ((Set.finite_singleton (1:ℝ)).insert 0).isClosed
  have nU : U ∈ 𝓝ˢ S := mem_nhdsSet_iff_forall.mpr fun x hx => op.mem_nhds (by
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact Or.inl (by rw [h]; norm_num)
    · have h' : x = 1 := h
      exact Or.inr (by rw [h']; norm_num))
  have aU : ContDiffOn ℝ ∞ a U := contDiffOn_const.congr fun x hx =>
    hx.elim (aL x) (aR x)
  obtain ⟨v,vc,near,fixv,_⟩ := ac.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞)
    (ε:=fun _ => (1:ℝ)/2) continuous_const (fun _ => by norm_num) cS nU aU
  have vn (t : ℝ) : v t ≠ 0 := by
    intro h
    have close := near t
    rw [h,dist_zero_left,an] at close
    norm_num at close
  let k := fun t => normalize (v t)
  have kc : Continuous k := (vc.continuous.norm.inv₀ fun t => norm_ne_zero_iff.mpr (vn t)).smul vc.continuous
  have kn (t : ℝ) : ‖k t‖ = 1 := norm_normalize (vn t)
  obtain ⟨w,wn,avoid⟩ := normalCurve_omits_antipodes hq v vc
  have pole1 (t : ℝ) : 1 + inner ℝ (a t) (k t) ≠ 0 :=
    (denominator_pos _ _ (an t) (kn t) (antipode_excluded_by_half_error _ _ (an t) (near t))).ne'
  have pole2 (t : ℝ) : 1 + inner ℝ (k t) w ≠ 0 :=
    (denominator_pos _ _ (kn t) wn (avoid t)).ne'
  have endpoints (t : ℝ) (ht : t ∈ S) : a t = b ∧ k t = b := by
    have ea : a t = b := by
      rcases Set.mem_insert_iff.mp ht with z | o
      · apply aL; rw [z]; norm_num
      · have o' : t = 1 := o
        apply aR; rw [o']; norm_num
    exact ⟨ea,by change normalize (v t) = b; rw [fixv ht,ea,normalize_eq_self_of_norm_eq_one bnorm]⟩
  have ep₀ := endpoints 0 (by simp [S])
  have ep₁ := endpoints 1 (by simp [S])
  have bden : 1 + inner ℝ b w ≠ 0 := by simpa only [ep₀.2] using pole2 0
  let invR := (lineRotation b w).symm
  let T := fun t : ℝ => invR.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((rotation (k t) w).comp (rotation (a t) (k t)))
  have tc : Continuous T := continuous_const.clm_comp
    ((normalRotation_continuous kc continuous_const pole2).clm_comp
      (normalRotation_continuous ac kc pole1))
  have isoNorm (t : ℝ) (z : E q) : ‖T t z‖ = ‖z‖ := by
    change ‖invR (rotation (k t) w (rotation (a t) (k t) z))‖ = _
    rw [rotation_eq_lineRotation _ _ (kn t) wn (pole2 t),
      rotation_eq_lineRotation _ _ (an t) (kn t) (pole1 t)]
    simp
  have fixed (t : ℝ) : T t (a t) = b := by
    change invR (rotation (k t) w (rotation (a t) (k t) (a t))) = b
    rw [rotation_sends_held _ _ (an t) (kn t) (pole1 t),
      rotation_sends_held _ _ (kn t) wn (pole2 t)]
    have bh := rotation_sends_held b w bnorm wn bden
    rw [rotation_eq_lineRotation _ _ bnorm wn bden] at bh
    exact (lineRotation b w).symm_apply_eq.mpr bh.symm
  have atEnds (t : ℝ) (ht : t ∈ S) (z : E q) : T t z = z := by
    obtain ⟨atB,ktB⟩ := endpoints t ht
    change invR (rotation (k t) w (rotation (a t) (k t) z)) = z
    rw [atB,ktB]
    have self : rotation b b z = z := by simp [rotation,skew]
    rw [self,rotation_eq_lineRotation _ _ bnorm wn bden]
    exact (lineRotation b w).symm_apply_apply z
  let raw := fun p : Icc (0:ℝ) 1 × X => (H.extend (2*p.1.1-1/2) p.2).1
  have ct : Continuous (fun p : Icc (0:ℝ) 1 × X => 2*p.1.1-1/2) :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
  have rc : Continuous raw := continuous_subtype_val.comp
    (H.extend.uncurry.continuous.comp (ct.prodMk continuous_snd))
  have ct' : Continuous (fun p : Icc (0:ℝ) 1 × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have acted : Continuous (fun p : Icc (0:ℝ) 1 × X => T p.1.1 (raw p)) :=
    (tc.comp ct').clm_apply rc
  have hsphere (p : Icc (0:ℝ) 1 × X) : T p.1.1 (raw p) ∈ sphere (0:E q) 1 := by
    rw [mem_sphere,dist_zero_right,isoNorm]
    simpa only [mem_sphere,dist_zero_right] using (H.extend (2*p.1.1-1/2) p.2).2
  let K : C(Icc (0:ℝ) 1 × X, sphere (0:E q) 1) :=
    ⟨fun p => ⟨T p.1.1 (raw p),hsphere p⟩,acted.subtype_mk hsphere⟩
  refine ⟨{toContinuousMap := K,map_zero_left := ?_,map_one_left := ?_},?_⟩
  · intro x
    apply Subtype.ext
    change T 0 (raw (0,x)) = _
    rw [atEnds 0 (by simp [S])]
    exact congrArg Subtype.val (H.extend_apply_of_le_zero (by norm_num) x)
  · intro x
    apply Subtype.ext
    change T 1 (raw (1,x)) = _
    rw [atEnds 1 (by simp [S])]
    exact congrArg Subtype.val (H.extend_apply_of_one_le (by norm_num) x)
  · intro t
    apply Subtype.ext
    change T t.1 (a t.1) = b
    exact fixed t.1

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Metric NormedSpace
open scoped Topology

private def normalFiberDirection {q : ℕ} :
    C({v : E q // v ≠ 0}, sphere (0:E q) 1) :=
  ⟨normalDiskDirection, ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.2).smul
    continuous_subtype_val).subtype_mk _⟩

/-- Turn a free homotopy of nonzero sections into one fixing their common
value at an indicated source point. Restore the original endpoint lengths. -/
theorem normalPuncturedHomotopy_fix_basepoint {q : ℕ} (hq : 2 < q)
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (x₀ : X)
    (f g : C(X,{v : E q // v ≠ 0})) (base : f x₀ = g x₀) (H : f.Homotopy g) :
    ∃ K : f.Homotopy g, ∀ t : Icc (0:ℝ) 1, K (t,x₀) = f x₀ := by
  let d := normalFiberDirection (q:=q)
  obtain ⟨J,hJ⟩ := normalSphereHomotopy_fix_basepoint hq x₀ (d.comp f) (d.comp g)
    (congrArg d base) ((ContinuousMap.Homotopy.refl d).comp H)
  let len := fun p : Icc (0:ℝ) 1 × X => (1-p.1.1)*‖(f p.2).1‖ + p.1.1*‖(g p.2).1‖
  have lc : Continuous len := by
    unfold len
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp (f.continuous.comp continuous_snd)).norm)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)).norm)
  have positive (p : Icc (0:ℝ) 1 × X) : 0 < len p := by
    by_cases h : p.1.1 = 0
    · simpa [len,h] using norm_pos_iff.mpr (f p.2).2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.2.2) (norm_nonneg _))
        (mul_pos (lt_of_le_of_ne p.1.2.1 (Ne.symm h)) (norm_pos_iff.mpr (g p.2).2))
  have hnz (p : Icc (0:ℝ) 1 × X) : len p • (J p).1 ≠ 0 := by
    have ju : ‖(J p).1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using (J p).2
    exact smul_ne_zero (positive p).ne' (fun e => by rw [e,norm_zero] at ju; norm_num at ju)
  let K : C(Icc (0:ℝ) 1 × X,{v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨len p • (J p).1,hnz p⟩,
      (lc.smul (continuous_subtype_val.comp J.continuous)).subtype_mk hnz⟩
  refine ⟨{toContinuousMap := K,map_zero_left := ?_,map_one_left := ?_},?_⟩
  · intro x
    apply Subtype.ext
    change len (0,x) • (J (0,x)).1 = _
    have hj : J (0,x) = d (f x) := J.map_zero_left x
    have hlen : len (0,x) = ‖(f x).1‖ := by simp [len]
    rw [hj,hlen]
    change ‖(f x).1‖ • NormedSpace.normalize (f x).1 = (f x).1
    exact norm_smul_normalize _
  · intro x
    apply Subtype.ext
    change len (1,x) • (J (1,x)).1 = _
    have hj : J (1,x) = d (g x) := J.map_one_left x
    have hlen : len (1,x) = ‖(g x).1‖ := by simp [len]
    rw [hj,hlen]
    change ‖(g x).1‖ • NormedSpace.normalize (g x).1 = (g x).1
    exact norm_smul_normalize _
  · intro t
    apply Subtype.ext
    change len (t,x₀) • (J (t,x₀)).1 = _
    rw [hJ t]
    have l : len (t,x₀) = ‖(f x₀).1‖ := by dsimp [len]; rw [← base]; ring
    rw [l]
    exact norm_smul_normalize _

/-- The common direction parameter on the two radius-one-half spheres.
The outgoing axial coordinate is reversed on the left sphere. -/
def normalCapDirection {r : ℕ} (p : normalTubeSphere r) : normalTubeSphere r :=
  ⟨(2*|p.1.1|-1, (2:ℝ) • (normalTubePinch 1 p.1).2),by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [normalTubePinch_paired_spheres p]⟩

private theorem normalCapDirection_continuous {r : ℕ} :
    Continuous (normalCapDirection (r:=r)) := by
  have p : Continuous (fun z : normalTubeSphere r => normalTubePinch 1 z.1) :=
    normalTubePinch_continuous.comp (continuous_const.prodMk continuous_subtype_val)
  apply Continuous.subtype_mk
  exact ((continuous_const.mul (continuous_abs.comp (continuous_fst.comp continuous_subtype_val))).sub
    continuous_const).prodMk ((continuous_const (y := (2:ℝ))).smul p.snd)

private def normalCapSouth (r : ℕ) : normalTubeSphere r := ⟨(-1,0),by norm_num⟩

private theorem normalCapDirection_equator {r : ℕ} (p : normalTubeSphere r) (hp : p.1.1 = 0) :
    normalCapDirection p = normalCapSouth r := by
  apply Subtype.ext
  simp [normalCapDirection,normalTubePinch,normalNeckScale,normalCapSouth,hp]

private theorem normalCapDirection_fold_one {r : ℕ} (p : normalTubeSphere r) :
    normalCapDirection (normalTubeFold 1 p) = normalCapDirection p := by
  have hrad : 1 - ‖p.1.2‖^2 = p.1.1^2 := by linarith [p.2]
  apply Subtype.ext
  simp [normalCapDirection,normalTubeFold,normalTubePinch,normalNeckScale,hrad,Real.sqrt_sq_eq_abs]

/-- A homotopy of the two oppositely parametrized small-sphere maps
contracts the pinched outer trace. Along the equator its parameter is
the south pole. Correcting the free homotopy there permits the gluing. -/
theorem normalPinchedTube_nullhomotopy_of_capHomotopy {r q : ℕ} (hq : 2 < q)
    (L R P : C(normalTubeSphere r,{v : E q // v ≠ 0}))
    (base : L (normalCapSouth r) = R (normalCapSouth r)) (H : L.Homotopy R)
    (left : ∀ p : normalTubeSphere r, p.1.1 ≤ 0 → P p = L (normalCapDirection p))
    (right : ∀ p : normalTubeSphere r, 0 ≤ p.1.1 → P p = R (normalCapDirection p)) :
    ∃ b : {v : E q // v ≠ 0}, Nonempty ((ContinuousMap.const _ b).Homotopy P) := by
  letI : LocallyCompactSpace (normalTubeSphere r) :=
    (isClosed_eq (continuous_fst.pow 2 |>.add (continuous_snd.norm.pow 2))
      continuous_const).locallyCompactSpace
  obtain ⟨K,neck⟩ := normalPuncturedHomotopy_fix_basepoint hq (normalCapSouth r) L R base H
  let D : C(normalTubeSphere r,{v : E q // v ≠ 0}) := R.comp ⟨_,normalCapDirection_continuous⟩
  let h := fun p : Icc (0:ℝ) 1 × normalTubeSphere r =>
    if p.2.1.1 ≤ 0 then K (p.1,normalCapDirection p.2) else R (normalCapDirection p.2)
  have hc : Continuous h := by
    apply continuous_if_le (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const (K.continuous.comp (continuous_fst.prodMk
        (normalCapDirection_continuous.comp continuous_snd))).continuousOn
      (R.continuous.comp (normalCapDirection_continuous.comp continuous_snd)).continuousOn
    intro p hp
    change K (p.1,normalCapDirection p.2) = R (normalCapDirection p.2)
    rw [normalCapDirection_equator p.2 hp,neck,base]
  let deform : P.Homotopy D := {
    toContinuousMap := ⟨h,hc⟩
    map_zero_left := by
      intro p
      change (if p.1.1 ≤ 0 then K (0,normalCapDirection p) else R (normalCapDirection p)) = P p
      split_ifs with hp
      · exact (K.map_zero_left _).trans (left p hp).symm
      · exact (right p (le_of_not_ge hp)).symm
    map_one_left := by
      intro p
      change (if p.1.1 ≤ 0 then K (1,normalCapDirection p) else R (normalCapDirection p)) = _
      split_ifs
      · exact K.map_one_left _
      · rfl }
  let north : normalTubeSphere r := ⟨(1,0),by norm_num⟩
  let contract : (ContinuousMap.const _ (D north)).Homotopy D := {
    toContinuousMap := ⟨_,D.continuous.comp normalTubeFold_continuous⟩
    map_zero_left := by
      intro p
      change D (normalTubeFold 0 p) = D north
      congr 1
      exact Subtype.ext (by simp [normalTubeFold,north])
    map_one_left := by
      intro p
      exact congrArg R (normalCapDirection_fold_one p) }
  exact ⟨D north,⟨contract.trans deform.symm⟩⟩

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped Topology

private theorem normalTubeSphere_ne_zero {r : ℕ} (p : normalTubeSphere r) : p.1 ≠ 0 := by
  intro h
  have hh := p.2
  rw [h] at hh
  norm_num at hh

private theorem normalTubeSphere_norm_le {r : ℕ} (p : normalTubeSphere r) : ‖p.1‖ ≤ 1 := by
  change max ‖p.1.1‖ ‖p.1.2‖ ≤ 1
  rw [max_le_iff,Real.norm_eq_abs,abs_le]
  constructor
  · constructor <;> nlinarith [p.2,sq_nonneg ‖p.1.2‖]
  · nlinarith [p.2,sq_nonneg p.1.1,norm_nonneg p.1.2]

/-- A section with a regular center and no further zeros out to radius
one half has the actual Jacobian as its small-sphere homotopy class.
The direction sphere uses the axial and transverse tube coordinates. -/
theorem normalRegularCapTrace {r q : ℕ} (f : ℝ × E r → E q) (fc : Continuous f)
    (fz : f 0 = 0) (A : (ℝ × E r) ≃L[ℝ] E q)
    (deriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (nz : ∀ (s : ℝ), 0 < s → s ≤ 1/2 → ∀ p : normalTubeSphere r, f (s • p.1) ≠ 0) :
    ∃ L F : C(normalTubeSphere r,{v : E q // v ≠ 0}),
      (∀ p, (L p).1 = A p.1) ∧ (∀ p, (F p).1 = f ((1/2:ℝ) • p.1)) ∧
      Nonempty (L.Homotopy F) := by
  let X := ℝ × E r
  have compD := A.symm.toContinuousLinearMap.hasFDerivAt.comp 0 deriv
  have idD : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    intro z
    exact A.symm_apply_apply z
  rw [idD] at compD
  obtain ⟨R,Rpos,close⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp compD).bound (show (0:ℝ) < 1/2 by norm_num))
  let δ := min (R/2) (1/2)
  have dp : 0 < δ := lt_min (half_pos Rpos) (by norm_num)
  have db : δ ≤ 1/2 := min_le_right _ _
  have dr : δ < R := (min_le_left _ _).trans_lt (half_lt_self Rpos)
  let y := fun p : normalTubeSphere r => δ • p.1
  have yn (p : normalTubeSphere r) : y p ≠ 0 := smul_ne_zero dp.ne' (normalTubeSphere_ne_zero p)
  let err := fun p : normalTubeSphere r => A.symm (f (y p)) - y p
  have bound (p : normalTubeSphere r) : ‖err p‖ ≤ 1/2*‖y p‖ := by
    have hb : y p ∈ ball (0:X) R := by
      rw [mem_ball,dist_zero_right]
      change ‖δ • p.1‖ < R
      rw [norm_smul,Real.norm_of_nonneg dp.le]
      exact (mul_le_of_le_one_right dp.le (normalTubeSphere_norm_le p)).trans_lt dr
    have estimate := close hb
    change ‖A.symm (f (0+y p)) - A.symm (f 0) - y p‖ ≤ 1/2*‖y p‖ at estimate
    simpa only [err,zero_add,fz,map_zero,sub_zero] using estimate
  let k := fun t : Icc (0:ℝ) 1 => (1-t.1)/δ + t.1
  have kp (t : Icc (0:ℝ) 1) : 0 < k t := by
    by_cases h : t.1 = 0
    · simpa [k,h] using one_div_pos.mpr dp
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr t.2.2) dp.le)
        (lt_of_le_of_ne t.2.1 (Ne.symm h))
  let h := fun p : Icc (0:ℝ) 1 × normalTubeSphere r => k p.1 • A (y p.2 + p.1.1 • err p.2)
  have hn (p : Icc (0:ℝ) 1 × normalTubeSphere r) : h p ≠ 0 := by
    refine smul_ne_zero (kp p.1).ne' (fun hz => ?_)
    have hv := A.injective (hz.trans A.map_zero.symm)
    have hy : y p.2 = -(p.1.1 • err p.2) := calc
      y p.2 = y p.2 + p.1.1 • err p.2 - p.1.1 • err p.2 := (add_sub_cancel_right _ _).symm
      _ = _ := by rw [hv,zero_sub]
    have h₁ : ‖y p.2‖ ≤ ‖err p.2‖ := calc
      ‖y p.2‖ = ‖p.1.1 • err p.2‖ := (congrArg norm hy).trans (norm_neg _)
      _ = p.1.1 * ‖err p.2‖ := by rw [norm_smul,Real.norm_of_nonneg p.1.2.1]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) p.1.2.2
    linarith [bound p.2,norm_pos_iff.mpr (yn p.2)]
  have yc : Continuous y := by
    change Continuous (fun z : normalTubeSphere r => δ • z.1)
    exact (continuous_const (y:=δ)).smul continuous_subtype_val
  have ec : Continuous err := (A.symm.continuous.comp (fc.comp yc)).sub yc
  have kc : Continuous k := ((continuous_const.sub continuous_subtype_val).div_const _).add continuous_subtype_val
  have hc : Continuous h := (kc.comp continuous_fst).smul (A.continuous.comp
    ((yc.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul (ec.comp continuous_snd))))
  let H : C(Icc (0:ℝ) 1 × normalTubeSphere r,{v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨h p,hn p⟩,hc.subtype_mk _⟩
  let L : C(normalTubeSphere r,{v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨A p.1,fun he => normalTubeSphere_ne_zero p (A.injective (he.trans A.map_zero.symm))⟩,
      (A.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let D : C(normalTubeSphere r,{v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨f (y p),nz δ dp db p⟩,(fc.comp yc).subtype_mk _⟩
  let J : L.Homotopy D := {
    toContinuousMap := H
    map_zero_left := by
      intro z
      apply Subtype.ext
      change k 0 • A (y z + (0:ℝ) • err z) = A z.1
      simp [k,y,smul_smul,dp.ne']
    map_one_left := by
      intro z
      apply Subtype.ext
      change k 1 • A (y z + (1:ℝ) • err z) = f (y z)
      simp [k,err,add_comm] }
  let s := fun t : Icc (0:ℝ) 1 => δ+t.1*(1/2-δ)
  have sL (t : Icc (0:ℝ) 1) : 0 < s t := add_pos_of_pos_of_nonneg dp (mul_nonneg t.2.1 (sub_nonneg.mpr db))
  have sU (t : Icc (0:ℝ) 1) : s t ≤ 1/2 := by
    dsimp [s]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr db) t.2.2]
  let F : C(normalTubeSphere r,{v : E q // v ≠ 0}) :=
    ⟨fun p => ⟨f ((1/2:ℝ) • p.1),nz _ (by norm_num) le_rfl p⟩,
      (fc.comp ((continuous_const (y:=(1/2:ℝ))).smul continuous_subtype_val)).subtype_mk _⟩
  let G : D.Homotopy F := {
    toContinuousMap :=
      ⟨fun p => ⟨f (s p.1 • p.2.1), nz _ (sL p.1) (sU p.1) p.2⟩,
        (fc.comp ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
          continuous_const)).smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := by intro z; apply Subtype.ext; simp [s,D,y]
    map_one_left := by intro z; apply Subtype.ext; simp [s,F] }
  exact ⟨L,F,fun _ => rfl,fun _ => rfl,⟨J.trans G⟩⟩

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Metric
open scoped Topology

/-- Coordinates centered at either marked zero. The left chart reverses
the axial direction and the right chart preserves it. -/
def normalCapChart {r : ℕ} (σ : ℝ) (z : ℝ × E r) : ℝ × E r := (σ*(1/2+z.1),z.2)

private theorem normalCapChart_continuous {r : ℕ} (σ : ℝ) :
    Continuous (normalCapChart (r:=r) σ) :=
  (continuous_const.mul (continuous_const.add continuous_fst)).prodMk continuous_snd

private theorem normalCapChart_at_direction {r : ℕ} (σ : ℝ) (p : normalTubeSphere r)
    (sgn : σ*|p.1.1| = p.1.1) :
    normalCapChart σ ((1/2:ℝ) • (normalCapDirection p).1) = normalTubePinch 1 p.1 := by
  apply Prod.ext
  · change σ*(1/2 + (1/2)*(2*|p.1.1|-1)) = p.1.1
    calc
      _ = σ*|p.1.1| := by ring
      _ = _ := sgn
  · change (1/2:ℝ) • ((2:ℝ) • (normalTubePinch 1 p.1).2) = _
    rw [smul_smul]
    norm_num

private theorem normalCapChart_nonzero {r q : ℕ} (f : ℝ × E r → E q)
    (zeros : ∀ z : ℝ × E r, z.1^2 + ‖z.2‖^2 ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0))
    (σ : ℝ) (sign : σ = -1 ∨ σ = 1) (s : ℝ) (sp : 0 < s) (sb : s ≤ 1/2)
    (p : normalTubeSphere r) : f (normalCapChart σ (s • p.1)) ≠ 0 := by
  have σsq : σ^2=1 := by rcases sign with h | h <;> rw [h] <;> norm_num
  let z := normalCapChart σ (s • p.1)
  have ax : z.1 = σ*(1/2 + s*p.1.1) := rfl
  have vt : ‖z.2‖^2 = s^2 * ‖p.1.2‖^2 := by
    change ‖s • p.1.2‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg sp.le,mul_pow]
  have sphere : (z.1-σ/2)^2 + ‖z.2‖^2 = s^2 := by
    rw [ax,vt,show σ*(1/2+s*p.1.1)-σ/2=σ*(s*p.1.1) by ring,mul_pow,σsq,one_mul,mul_pow,
      ← mul_add,p.2,mul_one]
  have disk : z.1^2 + ‖z.2‖^2 ≤ 1 := by
    have pa : p.1.1 ≤ 1 := by nlinarith [p.2,sq_nonneg ‖p.1.2‖]
    have eq : z.1^2+‖z.2‖^2 = 1/4+s*p.1.1+s^2 := by
      rw [ax,mul_pow,σsq,one_mul,vt]
      nlinarith [congrArg (fun a : ℝ => s^2*a) p.2]
    rw [eq]
    nlinarith [mul_le_of_le_one_right sp.le pa,mul_self_le_mul_self sp.le sb]
  intro zero
  have roots := zeros z disk zero
  rcases sign with rfl | rfl <;> rcases roots with h | h <;>
    rw [h] at sphere <;> norm_num at sphere <;> nlinarith [sq_pos_of_pos sp]

/-- The boundary trace of an arbitrary pair of regular zeros of opposite
local index contracts in the punctured target. In the reflected left
chart the Jacobian sign agrees with the right chart. The proof constructs
the two cap homotopies, their common-neck adjustment, and the final fill. -/
theorem oppositeRegularPair_tubeTrace_nullhomotopy {r q : ℕ} (hq : 2 < q)
    (f : ℝ × E r → E q) (fc : Continuous f)
    (zeros : ∀ z : ℝ × E r, z.1^2 + ‖z.2‖^2 ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0))
    (zeroL : f ((-1/2:ℝ),0) = 0) (zeroR : f ((1/2:ℝ),0) = 0)
    (AL AR : (ℝ × E r) ≃L[ℝ] E q)
    (dL : HasFDerivAt (f ∘ normalCapChart (-1)) AL.toContinuousLinearMap 0)
    (dR : HasFDerivAt (f ∘ normalCapChart 1) AR.toContinuousLinearMap 0)
    (oppositeIndex : 0 < LinearMap.det (AL.symm.trans AR).toLinearMap) :
    ∃ B : C(normalTubeSphere r,{v : E q // v ≠ 0}), (∀ z, (B z).1 = f z.1) ∧
      ∃ b, Nonempty ((ContinuousMap.const _ b).Homotopy B) := by
  letI : Nontrivial (Fin q) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  obtain ⟨B,P,Bval,Pval,⟨pinch⟩⟩ := normalTubeTrace_pinchHomotopy f fc zeros
  have centerL : normalCapChart (r:=r) (-1) 0 = ((-1/2:ℝ),0) := by
    apply Prod.ext <;> norm_num [normalCapChart]
  have centerR : normalCapChart (r:=r) 1 0 = ((1/2:ℝ),0) := by
    apply Prod.ext <;> norm_num [normalCapChart]
  obtain ⟨JL,L,JLval,Lval,⟨localL⟩⟩ := normalRegularCapTrace (f ∘ normalCapChart (-1))
    (fc.comp (normalCapChart_continuous _)) (by simpa only [Function.comp_apply,centerL] using zeroL) AL dL
    (normalCapChart_nonzero f zeros _ (Or.inl rfl))
  obtain ⟨JR,R,JRval,Rval,⟨localR⟩⟩ := normalRegularCapTrace (f ∘ normalCapChart 1)
    (fc.comp (normalCapChart_continuous _)) (by simpa only [Function.comp_apply,centerR] using zeroR) AR dR
    (normalCapChart_nonzero f zeros _ (Or.inr rfl))
  let i := ContinuousLinearEquiv.refl ℝ (E q)
  have detI : i.toLinearMap.det = 1 := LinearMap.det_id
  obtain ⟨M,M₀,M₁⟩ := equalOrientationJacobianHomotopy (AL.symm.trans AR) i
    (by rw [detI,div_one]; exact oppositeIndex)
  let path : JL.Homotopy JR := {
    toContinuousMap := ⟨fun z => M (z.1,JL z.2),
      M.continuous.comp (continuous_fst.prodMk (JL.continuous.comp continuous_snd))⟩
    map_zero_left := by
      intro z
      apply Subtype.ext
      exact M₀ (JL z)
    map_one_left := by
      intro z
      apply Subtype.ext
      exact (M₁ (JL z)).trans (by rw [JLval,JRval]; simp) }
  have base : L (normalCapSouth r) = R (normalCapSouth r) := by
    apply Subtype.ext
    rw [Lval,Rval]
    simp [normalCapSouth,normalCapChart]
  have left (p : normalTubeSphere r) (hp : p.1.1 ≤ 0) : P p = L (normalCapDirection p) := by
    apply Subtype.ext
    rw [Pval,Lval,Function.comp_apply,normalCapChart_at_direction _ p (by rw [abs_of_nonpos hp]; ring)]
  have right (p : normalTubeSphere r) (hp : 0 ≤ p.1.1) : P p = R (normalCapDirection p) := by
    apply Subtype.ext
    rw [Pval,Rval,Function.comp_apply,normalCapChart_at_direction _ p (by rw [abs_of_nonneg hp,one_mul])]
  obtain ⟨b,⟨fill⟩⟩ := normalPinchedTube_nullhomotopy_of_capHomotopy hq L R P base
    (localL.symm.trans (path.trans localR)) left right
  exact ⟨B,Bval,b,⟨fill.trans pinch.symm⟩⟩

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter Metric
open scoped Topology ContDiff

def normalTubeRadiusSq {r : ℕ} (x : ℝ × E r) : ℝ := x.1^2+‖x.2‖^2

private theorem normalTubeRadiusSq_continuous {r : ℕ} : Continuous (normalTubeRadiusSq (r:=r)) :=
  (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)

private theorem normalTubeRadiusSq_smul {r : ℕ} (c : ℝ) (p : ℝ × E r) :
    normalTubeRadiusSq (c • p) = c^2 * normalTubeRadiusSq p := by
  change (c*p.1)^2 + ‖c • p.2‖^2 = c^2*(p.1^2 + ‖p.2‖^2)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  ring

private theorem normalTubeRadiusSq_pos {r : ℕ} {x : ℝ × E r} (hx : x ≠ 0) :
    0 < normalTubeRadiusSq x := by
  by_contra! h
  have z₁ : x.1 = 0 := by dsimp [normalTubeRadiusSq] at h; nlinarith [sq_nonneg ‖x.2‖]
  have z₂ : ‖x.2‖ = 0 := by dsimp [normalTubeRadiusSq] at h; nlinarith [sq_nonneg x.1]
  exact hx (Prod.ext z₁ (norm_eq_zero.mp z₂))

private def normalTubeDirection {r : ℕ} (x : {u : ℝ × E r // u ≠ 0}) : normalTubeSphere r :=
  ⟨(Real.sqrt (normalTubeRadiusSq x.1))⁻¹ • x.1,by
    change normalTubeRadiusSq _ = _
    rw [normalTubeRadiusSq_smul,inv_pow,Real.sq_sqrt (normalTubeRadiusSq_pos x.2).le,
      inv_mul_cancel₀ (normalTubeRadiusSq_pos x.2).ne']⟩

private theorem normalTubeDirection_continuous {r : ℕ} : Continuous (normalTubeDirection (r:=r)) := by
  apply Continuous.subtype_mk
  exact ((Real.continuous_sqrt.comp (normalTubeRadiusSq_continuous.comp continuous_subtype_val)).inv₀
    fun x => (Real.sqrt_pos.mpr (normalTubeRadiusSq_pos x.2)).ne').smul continuous_subtype_val

/-- Radially extend a tube boundary homotopy; its core is constant. -/
theorem normalTubeExtension_of_nullhomotopy {r : ℕ} {Y : Type*} [TopologicalSpace Y]
    (b : Y) (B : C(normalTubeSphere r,Y)) (H : (ContinuousMap.const _ b).Homotopy B) :
    ∃ fill : C(ℝ × E r,Y), (∀ z : normalTubeSphere r, fill z.1 = B z) ∧
      ∀ x : ℝ × E r, normalTubeRadiusSq x ≤ 1/2 → fill x = b := by
  classical
  letI : LocallyCompactSpace (normalTubeSphere r) :=
    (isClosed_eq (normalTubeRadiusSq_continuous (r:=r)) continuous_const).locallyCompactSpace
  let fill := fun x : ℝ × E r => if h : x = 0 then b else
    H.extend (2*normalTubeRadiusSq x-1) (normalTubeDirection ⟨x,h⟩)
  have core (x : ℝ × E r) (hx : normalTubeRadiusSq x ≤ 1/2) : fill x = b := by
    by_cases z : x = 0
    · simp [fill,z]
    · simp only [fill,dif_neg z]
      exact H.extend_apply_of_le_zero (by linarith) _
  have cont : ContinuousOn fill {x | x ≠ 0} := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun z : {x : ℝ × E r // x ≠ 0} => fill z.1)
    have hc : Continuous fun z : {x : ℝ × E r // x ≠ 0} =>
        H.extend.uncurry (2*normalTubeRadiusSq z.1-1,normalTubeDirection z) :=
      H.extend.uncurry.continuous.comp
        (((continuous_const.mul (normalTubeRadiusSq_continuous.comp continuous_subtype_val)).sub
          continuous_const).prodMk (normalTubeDirection_continuous (r:=r)))
    apply hc.congr
    intro z
    simp [fill,z.2,ContinuousMap.uncurry]
  have good : Continuous fill := continuous_iff_continuousAt.mpr fun x => by
    by_cases h : x = 0
    · subst x
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [normalTubeRadiusSq_continuous.continuousAt.eventually_lt_const
        (show normalTubeRadiusSq (0:ℝ × E r) < 1/2 by norm_num [normalTubeRadiusSq])] with y hy
      exact core y hy.le
    · exact cont.continuousAt ((isClosed_singleton : IsClosed ({0} : Set (ℝ × E r))).isOpen_compl.mem_nhds
        (show x ∈ ({0} : Set (ℝ × E r))ᶜ from h))
  refine ⟨⟨fill,good⟩,?_,core⟩
  intro z
  have zne := normalTubeSphere_ne_zero z
  have rad : normalTubeRadiusSq z.1 = 1 := z.2
  have same : normalTubeDirection ⟨z.1,zne⟩ = z := by
    apply Subtype.ext
    simp [normalTubeDirection,rad]
  change fill z.1 = _
  simp only [fill,dif_neg zne,same]
  exact H.extend_apply_of_one_le (by rw [rad]; norm_num) z

/-- Cancel two regular zeros of opposite local index in tube coordinates.
The new smooth section equals the old one outside the radius-two tube and
keeps precisely the old zero set there. All hypotheses concern the initial
section, its collar, and the two ordinary Jacobians. -/
theorem cancelOppositeRegularPair_inTube {r q : ℕ} (hq : 2 < q)
    (f : ℝ × E r → E q) (hf : ContDiff ℝ ∞ f)
    (zeros : ∀ z : ℝ × E r, normalTubeRadiusSq z ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0))
    (annulus : ∀ z : ℝ × E r, 1 ≤ normalTubeRadiusSq z → normalTubeRadiusSq z ≤ 4 → f z ≠ 0)
    (zeroL : f ((-1/2:ℝ),0) = 0) (zeroR : f ((1/2:ℝ),0) = 0)
    (AL AR : (ℝ × E r) ≃L[ℝ] E q)
    (dL : HasFDerivAt (f ∘ normalCapChart (-1)) AL.toContinuousLinearMap 0)
    (dR : HasFDerivAt (f ∘ normalCapChart 1) AR.toContinuousLinearMap 0)
    (oppositeIndex : 0 < LinearMap.det (AL.symm.trans AR).toLinearMap) :
    ∃ g : ℝ × E r → E q, ContDiff ℝ ∞ g ∧ EqOn g f {x | 4 ≤ normalTubeRadiusSq x} ∧
      ∀ x, g x = 0 ↔ 4 ≤ normalTubeRadiusSq x ∧ f x = 0 := by
  classical
  obtain ⟨B,hB,b,⟨H⟩⟩ := oppositeRegularPair_tubeTrace_nullhomotopy hq f hf.continuous
    zeros zeroL zeroR AL AR dL dR oppositeIndex
  obtain ⟨fill,boundary,_⟩ := normalTubeExtension_of_nullhomotopy b B H
  let joined := fun x : ℝ × E r => if normalTubeRadiusSq x ≤ 1 then (fill x).1 else f x
  have cont : Continuous joined := by
    apply continuous_if_le normalTubeRadiusSq_continuous continuous_const
      (continuous_subtype_val.comp fill.continuous).continuousOn hf.continuous.continuousOn
    intro x hx
    exact (congrArg Subtype.val (boundary ⟨x,hx⟩)).trans (hB ⟨x,hx⟩)
  have nz (x : ℝ × E r) (hx : normalTubeRadiusSq x ≤ 4) : joined x ≠ 0 := by
    by_cases hin : normalTubeRadiusSq x ≤ 1
    · simpa only [joined,if_pos hin] using (fill x).2
    · simpa only [joined,if_neg hin] using annulus x (le_of_not_ge hin) hx
  have agree : EqOn joined f {x | 1 < normalTubeRadiusSq x} := fun x hx => if_neg (not_le_of_gt hx)
  have closed : IsClosed {x : ℝ × E r | 4 ≤ normalTubeRadiusSq x} :=
    isClosed_le continuous_const normalTubeRadiusSq_continuous
  have collar : {x : ℝ × E r | 1 < normalTubeRadiusSq x} ∈ 𝓝ˢ {x : ℝ × E r | 4 ≤ normalTubeRadiusSq x} := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    exact (isOpen_lt continuous_const normalTubeRadiusSq_continuous).mem_nhds ((by norm_num : (1:ℝ)<4).trans_le hx)
  let ε := fun x : ℝ × E r => max ‖joined x‖ (normalTubeRadiusSq x - 4)
  have εc : Continuous ε := cont.norm.max (normalTubeRadiusSq_continuous.sub continuous_const)
  have εpos (x : ℝ × E r) : 0 < ε x := by
    rcases le_or_gt (normalTubeRadiusSq x) 4 with hx | hx
    · exact (norm_pos_iff.mpr (nz x hx)).trans_le (le_max_left _ _)
    · exact (sub_pos.mpr hx).trans_le (le_max_right _ _)
  obtain ⟨g,reg,near,same,_⟩ := cont.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) εc εpos
    closed collar (hf.contDiffOn.congr agree)
  have exterior : EqOn g f {x | 4 ≤ normalTubeRadiusSq x} :=
    fun x hx => (same hx).trans (agree ((by norm_num : (1:ℝ)<4).trans_le hx))
  refine ⟨g,reg,exterior,?_⟩
  intro x
  by_cases hx : 4 ≤ normalTubeRadiusSq x
  · simp only [exterior hx,hx,true_and]
  · simp only [hx,false_and,iff_false]
    intro vanish
    have small := near x
    have hle : normalTubeRadiusSq x - 4 ≤ ‖joined x‖ := (sub_nonpos.mpr (le_of_not_ge hx)).trans (norm_nonneg _)
    rw [vanish,dist_zero_left] at small
    exact (lt_irrefl _) (small.trans_le (max_eq_left hle).le)

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open scoped ContDiff

private def normalTubeReflection (r : ℕ) : (ℝ × E r) ≃L[ℝ] (ℝ × E r) :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (E r))

private theorem normalTubeReflection_det (r : ℕ) :
    LinearMap.det (normalTubeReflection r).toLinearMap = -1 := by
  change LinearMap.det (LinearMap.prodMap (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toLinearMap
    (LinearMap.id : E r →ₗ[ℝ] E r)) = _
  rw [LinearMap.det_prodMap,LinearMap.det_ring,LinearMap.det_id,mul_one]
  rfl

/-- In the original tube orientation, the two ordinary Jacobians have
opposite signs exactly when their relative determinant is negative.
Changing the axial sign in the left cap turns it positive. -/
theorem normalTubeReflection_changes_index {r q : ℕ} (Jleft Jright : (ℝ × E r) ≃L[ℝ] E q) :
    LinearMap.det (((normalTubeReflection r).trans Jleft).symm.trans Jright).toLinearMap =
      -LinearMap.det (Jleft.symm.trans Jright).toLinearMap := by
  let refl := normalTubeReflection r
  let C : E q →ₗ[ℝ] E q := Jleft.toLinearMap.comp (refl.toLinearMap.comp Jleft.symm.toLinearMap)
  have cd : LinearMap.det C = -1 :=
    (LinearMap.det_conj refl.toLinearMap Jleft.toLinearEquiv).trans (normalTubeReflection_det r)
  have eq : ((refl.trans Jleft).symm.trans Jright).toLinearMap =
      (Jleft.symm.trans Jright).toLinearMap.comp C := by
    apply LinearMap.ext
    intro z
    change Jright (refl.symm (Jleft.symm z)) = Jright (Jleft.symm (Jleft (refl (Jleft.symm z))))
    rw [Jleft.symm_apply_apply]
    rfl
  rw [eq,LinearMap.det_comp,cd,mul_neg_one]

/-- The tube cancellation theorem stated solely in terms of derivatives
of the original local section at its two centers. -/
theorem cancelOppositeJacobianPair_inTube {r q : ℕ} (hq : 2 < q)
    (f : ℝ × E r → E q) (hf : ContDiff ℝ ∞ f)
    (zeros : ∀ z : ℝ × E r, normalTubeRadiusSq z ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0))
    (annulus : ∀ z : ℝ × E r, 1 ≤ normalTubeRadiusSq z → normalTubeRadiusSq z ≤ 4 → f z ≠ 0)
    (zeroL : f ((-1/2:ℝ),0) = 0) (zeroR : f ((1/2:ℝ),0) = 0)
    (Jleft Jright : (ℝ × E r) ≃L[ℝ] E q)
    (left : HasFDerivAt f Jleft.toContinuousLinearMap ((-1/2:ℝ),0))
    (right : HasFDerivAt f Jright.toContinuousLinearMap ((1/2:ℝ),0))
    (opposite : LinearMap.det (Jleft.symm.trans Jright).toLinearMap < 0) :
    ∃ g : ℝ × E r → E q, ContDiff ℝ ∞ g ∧ EqOn g f {x | 4 ≤ normalTubeRadiusSq x} ∧
      ∀ x, g x = 0 ↔ 4 ≤ normalTubeRadiusSq x ∧ f x = 0 := by
  let refl := normalTubeReflection r
  have L : HasFDerivAt (normalCapChart (r:=r) (-1)) refl.toContinuousLinearMap 0 := by
    have he : normalCapChart (r:=r) (-1) = fun x => ((-1/2:ℝ),(0:E r)) + refl x := by
      funext x
      apply Prod.ext
      · change -1*(1/2+x.1) = -1/2 + -x.1
        ring
      · exact (zero_add _).symm
    rw [he]
    exact refl.toContinuousLinearMap.hasFDerivAt.const_add _
  have R : HasFDerivAt (normalCapChart (r:=r) 1) (ContinuousLinearMap.id ℝ (ℝ × E r)) 0 := by
    have he : normalCapChart (r:=r) 1 = fun x => ((1/2:ℝ),(0:E r)) + x := by
      funext x
      apply Prod.ext
      · change 1*(1/2+x.1) = 1/2+x.1
        ring
      · exact (zero_add _).symm
    rw [he]
    exact (hasFDerivAt_id _).const_add _
  apply cancelOppositeRegularPair_inTube hq f hf zeros annulus zeroL zeroR (refl.trans Jleft) Jright
  · have src : normalCapChart (r:=r) (-1) 0 = ((-1/2:ℝ),0) := by
      apply Prod.ext <;> norm_num [normalCapChart]
    have hL : HasFDerivAt f Jleft.toContinuousLinearMap (normalCapChart (-1) 0) := src.symm ▸ left
    exact hL.comp 0 L
  · have src : normalCapChart (r:=r) 1 0 = ((1/2:ℝ),0) := by
      apply Prod.ext <;> norm_num [normalCapChart]
    have hR : HasFDerivAt f Jright.toContinuousLinearMap (normalCapChart 1 0) := src.symm ▸ right
    simpa using (hR.comp 0 R)
  · rw [normalTubeReflection_changes_index]
    exact neg_pos.mpr opposite

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference
open Filter
open scoped Topology

/-- After cancellation the remaining zeros have their original germs.
Consequently every remaining regular Jacobian and its index may be read
from the old section in the next cancellation step. -/
theorem normalTubeCancellation_remainingGerms {r q : ℕ} {f g : ℝ × E r → E q}
    (zeros : ∀ z : ℝ × E r, normalTubeRadiusSq z ≤ 1 → f z = 0 →
      z = ((-1/2:ℝ),0) ∨ z = ((1/2:ℝ),0))
    (annulus : ∀ z : ℝ × E r, 1 ≤ normalTubeRadiusSq z → normalTubeRadiusSq z ≤ 4 → f z ≠ 0)
    (same : EqOn g f {x | 4 ≤ normalTubeRadiusSq x})
    (newZeros : ∀ x, g x = 0 ↔ 4 ≤ normalTubeRadiusSq x ∧ f x = 0) :
    (∀ x, g x = 0 ↔ f x = 0 ∧ x ≠ ((-1/2:ℝ),0) ∧ x ≠ ((1/2:ℝ),0)) ∧
      ∀ x, g x = 0 → g =ᶠ[𝓝 x] f := by
  constructor
  · intro x
    rw [newZeros]
    constructor
    · rintro ⟨hr,hx⟩
      refine ⟨hx,?_,?_⟩ <;> intro he <;> rw [he] at hr <;> norm_num [normalTubeRadiusSq] at hr
    · rintro ⟨hx,hn,hp⟩
      refine ⟨?_,hx⟩
      by_contra! hr
      rcases le_or_gt (normalTubeRadiusSq x) 1 with small | large
      · exact (zeros x small hx).elim hn hp
      · exact annulus x large.le hr.le hx
  · intro x hx
    obtain ⟨hr,hz⟩ := (newZeros x).mp hx
    have strict : 4 < normalTubeRadiusSq x := lt_of_le_of_ne hr (fun eq =>
      annulus x (by linarith) eq.ge hz)
    filter_upwards [(isOpen_lt continuous_const normalTubeRadiusSq_continuous).mem_nhds strict] with y hy
    exact same hy.le

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference

private def stableNormalBlockCoordinates (n : ℕ) :
    (E n × (E n × ℝ)) ≃L[ℝ] E (2*n+1) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod] <;> omega)

/-- The tangent block, residual-section derivative, and chosen unit normal
as one square linear map. Both tangent inputs use the same frame. -/
def stableNormalBlockMap {n : ℕ} (T D : E n →ₗ[ℝ] E (2*n+1)) (N : E (2*n+1)) :
    (E n × (E n × ℝ)) →ₗ[ℝ] (E n × (E n × ℝ)) :=
  (stableNormalBlockCoordinates n).symm.toLinearMap.comp
    (T.coprod (D.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight N)))

def stableNormalBlockDet {n : ℕ} (T D : E n →ₗ[ℝ] E (2*n+1)) (N : E (2*n+1)) : ℝ :=
  LinearMap.det (stableNormalBlockMap T D N)

/-- Independent changes in the three input blocks contribute their three
determinants. This fixes a single ambient orientation everywhere. -/
theorem stableNormalBlockDet_precomp {n : ℕ} (T D : E n →ₗ[ℝ] E (2*n+1))
    (N : E (2*n+1)) (C Q : E n →ₗ[ℝ] E n) (a : ℝ) :
    stableNormalBlockDet (T.comp C) (D.comp Q) (a • N) =
      stableNormalBlockDet T D N * (C.det * Q.det * a) := by
  let H := C.prodMap (Q.prodMap (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
  have pack : stableNormalBlockMap (T.comp C) (D.comp Q) (a • N) =
      (stableNormalBlockMap T D N).comp H := by
    apply LinearMap.ext
    rintro ⟨u,v,t⟩
    change (stableNormalBlockCoordinates n).symm (T (C u)+(D (Q v)+t • (a • N))) =
      (stableNormalBlockCoordinates n).symm (T (C u)+(D (Q v)+(a*t) • N))
    rw [smul_smul,mul_comm t a]
  change (stableNormalBlockMap (T.comp C) (D.comp Q) (a • N)).det = _
  rw [pack,LinearMap.det_comp]
  change _ * (C.prodMap (Q.prodMap (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_ring]
  simp [stableNormalBlockDet,mul_assoc]

/-- A material change of tangent basis appears twice, so its determinant
contributes a positive square for every invertible change. -/
theorem stableNormalBlockDet_materialBasis {n : ℕ} (T D : E n →ₗ[ℝ] E (2*n+1))
    (N : E (2*n+1)) (C : E n ≃L[ℝ] E n) :
    stableNormalBlockDet (T.comp C.toLinearMap) (D.comp C.toLinearMap) N =
      stableNormalBlockDet T D N * (LinearMap.det C.toLinearMap)^2 := by
  simpa only [one_smul,mul_one,pow_two] using
    stableNormalBlockDet_precomp T D N C.toLinearMap C.toLinearMap 1

/-- If the field and its residual derivative change sign at a zero,
the signed block determinant acquires the factor (-1)^(n+1). -/
theorem stableNormalBlockDet_neg {n : ℕ} (T D : E n →ₗ[ℝ] E (2*n+1)) (N : E (2*n+1)) :
    stableNormalBlockDet T (-D) (-N) = (-1:ℝ)^(n+1) * stableNormalBlockDet T D N := by
  have he : D.comp ((-1:ℝ) • (LinearMap.id : E n →ₗ[ℝ] E n)) = -D := by ext x; simp
  have hd := stableNormalBlockDet_precomp T D N LinearMap.id
    ((-1:ℝ) • (LinearMap.id : E n →ₗ[ℝ] E n)) (-1)
  rw [he,LinearMap.det_smul] at hd
  simpa only [LinearMap.comp_id,neg_one_smul,LinearMap.det_id,one_mul,mul_one,
    finrank_euclideanSpace_fin,pow_succ,mul_comm (stableNormalBlockDet T D N)] using hd

/-- A tangent frame, a residual normal frame, and the distinguished normal
give a nonzero determinant anywhere along the tube. -/
theorem stableNormalBlockDet_frame_ne_zero {n : ℕ} (T B : E n →ₗ[ℝ] E (2*n+1))
    (N : E (2*n+1)) (hT : Function.Injective T) (hB : Function.Injective B) (hN : ‖N‖ = 1)
    (TB : ∀ u v, inner ℝ (T u) (B v) = 0) (TN : ∀ u, inner ℝ (T u) N = 0)
    (BN : ∀ v, inner ℝ (B v) N = 0) : stableNormalBlockDet T B N ≠ 0 := by
  apply fun hd => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd) ?_
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,v,t⟩ h
  have eq : T u + (B v + t • N) = 0 := (stableNormalBlockCoordinates n).symm.injective
    (h.trans ((stableNormalBlockCoordinates n).symm.map_zero).symm)
  have dt := congrArg (fun z => inner ℝ z N) eq
  have ht : t = 0 := by
    simpa only [inner_add_left,real_inner_smul_left,TN,BN,real_inner_self_eq_norm_sq,
      hN,one_pow,mul_one,zero_add,inner_zero_left] using dt
  have du := congrArg (fun z => inner ℝ (T u) z) eq
  have hu : T u = 0 := by
    have sq : ‖T u‖^2 = 0 := by
      simpa only [ht,zero_smul,add_zero,inner_add_right,TB,inner_zero_right,real_inner_self_eq_norm_sq]
        using du
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T u)])
  have hv : B v = 0 := by simpa only [hu,ht,zero_smul,add_zero,zero_add] using eq
  exact Prod.ext (hT (hu.trans T.map_zero.symm)) (Prod.ext (hB (hv.trans B.map_zero.symm)) ht)

/-- Continuity of the actual moving determinant only needs continuity of
each fixed input column. -/
theorem stableNormalBlockDet_continuousOn {n : ℕ} {X : Type*} [TopologicalSpace X] {U : Set X}
    (T B : X → E n →ₗ[ℝ] E (2*n+1)) (N : X → E (2*n+1))
    (hT : ∀ v, ContinuousOn (fun z => T z v) U)
    (hB : ∀ v, ContinuousOn (fun z => B z v) U) (hN : ContinuousOn N U) :
    ContinuousOn (fun z => stableNormalBlockDet (T z) (B z) (N z)) U := by
  let e := Module.finBasis ℝ (E n × (E n × ℝ))
  let M := fun z => LinearMap.toMatrix e e (stableNormalBlockMap (T z) (B z) (N z))
  have hc (v : E n × (E n × ℝ)) : ContinuousOn (fun z => stableNormalBlockMap (T z) (B z) (N z) v) U :=
    (stableNormalBlockCoordinates n).symm.continuous.comp_continuousOn
      ((hT v.1).add ((hB v.2.1).add (continuousOn_const.smul hN)))
  have cm : ContinuousOn M U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simpa only [M, LinearMap.toMatrix_apply, Function.comp_def,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using
      (e.coord i).toContinuousLinearMap.continuous.comp_continuousOn (hc (e j))
  have dm : ∀ z, (M z).det = stableNormalBlockDet (T z) (B z) (N z) := fun z =>
    LinearMap.det_toMatrix e _
  have eq : (fun z => stableNormalBlockDet (T z) (B z) (N z)) = (fun z => (M z).det) :=
    funext fun z => (dm z).symm
  rw [eq]
  simpa only [Function.comp_def, id_eq] using continuous_id.matrix_det.comp_continuousOn cm

/-- Nonvanishing of the frame determinant on the connected axis forces the
same sign at the two centers, also without any chosen orientation of the manifold. -/
theorem stableNormalFrame_same_sign {X : Type*} [TopologicalSpace X] {U : Set X}
    (connected : IsPreconnected U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    {δ : X → ℝ} (continuous : ContinuousOn δ U) (nonzero : ∀ x ∈ U, δ x ≠ 0) :
    0 < δ a * δ b := by
  have same {x y : X} (hx : x ∈ U) (hy : y ∈ U) (lo : δ x < 0) (hi : 0 < δ y) : False := by
    obtain ⟨v,hv,h⟩ := connected.intermediate_value hx hy continuous
      (show (0:ℝ) ∈ Icc (δ x) (δ y) from ⟨lo.le,hi.le⟩)
    exact nonzero v hv h
  rcases lt_or_gt_of_ne (nonzero a ha) with an | ap <;> rcases lt_or_gt_of_ne (nonzero b hb) with bn | bp
  · exact mul_pos_of_neg_of_neg an bn
  · exact (same ha hb an bp).elim
  · exact (same hb ha bn ap).elim
  · exact mul_pos ap bp

/-- The opposing stable zero indices are exactly opposite Jacobian signs
in the common tube coordinates. The frame factor has constant sign. -/
theorem opposite_tubeJacobian_of_stable_indices {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : E n ≃L[ℝ] V)
    (Tleft Bleft Tright Bright : E n →ₗ[ℝ] E (2*n+1)) (Nleft Nright : E (2*n+1))
    (Jleft Jright : V ≃L[ℝ] E n)
    (frame : 0 < stableNormalBlockDet Tleft Bleft Nleft * stableNormalBlockDet Tright Bright Nright)
    (indices : stableNormalBlockDet Tleft (Bleft.comp (e.trans Jleft).toLinearMap) Nleft *
      stableNormalBlockDet Tright (Bright.comp (e.trans Jright).toLinearMap) Nright < 0) :
    LinearMap.det (Jleft.symm.trans Jright).toLinearMap < 0 := by
  let Q := Jleft.symm.trans Jright
  let L := e.trans Jleft
  let R := e.trans Jright
  have fac (T B : E n →ₗ[ℝ] E (2*n+1)) (N : E (2*n+1)) (C : E n ≃L[ℝ] E n) :
      stableNormalBlockDet T (B.comp C.toLinearMap) N = stableNormalBlockDet T B N * C.toLinearMap.det := by
    simpa only [LinearMap.comp_id,one_smul,LinearMap.det_id,one_mul,mul_one] using
      stableNormalBlockDet_precomp T B N LinearMap.id C.toLinearMap 1
  have neg : (stableNormalBlockDet Tleft Bleft Nleft * stableNormalBlockDet Tright Bright Nright) *
      (L.toLinearMap.det * R.toLinearMap.det) < 0 := by
    rw [fac,fac] at indices
    convert indices using 1 <;> ring
  have prod := (mul_neg_iff.mp neg).resolve_right (fun h => (not_lt_of_ge frame.le) h.1)
  have hR : R.toLinearMap = Q.toLinearMap.comp L.toLinearMap := by ext x; simp [Q,L,R]
  have rel : L.toLinearMap.det * R.toLinearMap.det =
      Q.toLinearMap.det * L.toLinearMap.det^2 := by rw [hR,LinearMap.det_comp]; ring
  have pos : 0 < L.toLinearMap.det^2 := sq_pos_of_ne_zero L.toLinearEquiv.isUnit_det'.ne_zero
  rw [rel] at prod
  exact (mul_neg_iff.mp prod.2).resolve_left (fun h => (not_lt_of_ge pos.le) h.2) |>.1

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference

/-- Stabilization by the fixed last normal multiplies every old relative
determinant by the same nonzero real scalar. Thus the old signed matching
in odd dimension uses the actual stabilized indices, on every component. -/
theorem stableNormalBlockDet_stabilization {n : ℕ} (e : E 1) (he : e ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (T D : E n →ₗ[ℝ] E (2*n)),
      stableNormalBlockDet ((graphLeft (2*n) 1).toLinearMap.comp T)
        ((graphLeft (2*n) 1).toLinearMap.comp D) (graphRight (2*n) 1 e) =
      c * NewBatch10.relativeZeroDet (EuclideanSpace.basisFun (Fin n) ℝ).toBasis T D := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let order : Fin n ⊕ Fin n ≃ Fin (2*n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let amb := (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis.reindex order.symm
  let mat := b.prod b
  let W := mat.equiv amb (Equiv.refl _)
  let r := LinearEquiv.prodAssoc ℝ (E n) (E n) ℝ
  let l := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e
  let pack := (stableNormalBlockCoordinates n).symm.toLinearMap.comp
    ((graphConcat (2*n) 1).toLinearMap.comp ((W.toLinearMap.prodMap l).comp r.symm.toLinearMap))
  have packInj : Function.Injective pack := by
    rintro ⟨u,v,t⟩ ⟨u',v',s⟩ h
    change (stableNormalBlockCoordinates n).symm (graphConcat (2*n) 1 (W (u,v), t • e)) =
      (stableNormalBlockCoordinates n).symm (graphConcat (2*n) 1 (W (u',v'), s • e)) at h
    have pair := (graphConcat (2*n) 1).injective ((stableNormalBlockCoordinates n).symm.injective h)
    have uv := W.injective (congrArg Prod.fst pair)
    have ts : t = s := by
      have ee : (t-s) • e = 0 := by
        rw [sub_smul,sub_eq_zero]
        exact congrArg Prod.snd pair
      exact sub_eq_zero.mp ((smul_eq_zero.mp ee).resolve_right he)
    have hu : u = u' := congrArg (fun p : E n × E n => p.1) uv
    have hv : v = v' := congrArg (fun p : E n × E n => p.2) uv
    exact Prod.ext hu (Prod.ext hv ts)
  refine ⟨pack.det,fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr packInj),?_⟩
  intro T D
  let A := T.coprod D
  let C := W.symm.toLinearMap.comp A
  have Wbasis (j : Fin n ⊕ Fin n) : W.symm (amb j) = mat j := by
    apply W.injective
    rw [W.apply_symm_apply]
    simp only [W, Module.Basis.equiv_apply, Equiv.refl_apply]
  have idM : LinearMap.toMatrix amb mat W.symm.toLinearMap = 1 := by
    ext i j
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Wbasis,
      Module.Basis.repr_self_apply, Matrix.one_apply, eq_comm]
  have read : C.det = NewBatch10.relativeZeroDet b T D := by
    rw [← LinearMap.det_toMatrix mat C]
    change (LinearMap.toMatrix mat mat (W.symm.toLinearMap.comp A)).det =
      (LinearMap.toMatrix mat amb A).det
    rw [LinearMap.toMatrix_comp _ amb _,idM,Matrix.one_mul]
  let changePair := r.toLinearMap.comp ((C.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp r.symm.toLinearMap)
  have changeDet : changePair.det = C.det := by
    change (r.toLinearMap.comp ((C.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp r.symm.toLinearMap)).det = _
    rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  have factor : stableNormalBlockMap ((graphLeft (2*n) 1).toLinearMap.comp T)
      ((graphLeft (2*n) 1).toLinearMap.comp D) (graphRight (2*n) 1 e) =
      pack.comp changePair := by
    apply LinearMap.ext
    rintro ⟨u,v,t⟩
    change (stableNormalBlockCoordinates n).symm
      (graphLeft (2*n) 1 (T u) + (graphLeft (2*n) 1 (D v) + t • graphRight (2*n) 1 e)) =
      (stableNormalBlockCoordinates n).symm
        (graphConcat (2*n) 1 (W (W.symm (T u + D v)), t • e))
    rw [W.apply_symm_apply,graphLeft_apply,graphLeft_apply,graphRight_apply,← map_smul,
      ← map_add,← map_add]
    apply congrArg (stableNormalBlockCoordinates n).symm
    apply congrArg (graphConcat (2*n) 1)
    apply Prod.ext <;> simp
  change (stableNormalBlockMap _ _ _).det = _
  rw [factor,LinearMap.det_comp,changeDet,read]

/-- Reading the unstable determinant on material coordinates agrees with
reading it on the pushed-forward tangent basis used by normalZeroIndex. -/
theorem relativeZeroDet_push_basis {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (U : E n ≃ₗ[ℝ] V) (T D : V →ₗ[ℝ] E (2*n)) :
    NewBatch10.relativeZeroDet ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map U) T D =
      NewBatch10.relativeZeroDet (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (T.comp U.toLinearMap) (D.comp U.toLinearMap) := by
  unfold NewBatch10.relativeZeroDet
  congr 1

end CriticalEmbedding.Reference
