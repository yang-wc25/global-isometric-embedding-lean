import CriticalEmbedding.Foundations.Target
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The actual Euclidean reference graph

The two coordinate blocks are assembled in Euclidean space, with its sum of
squares norm. The ordinary product is used only as the domain of a continuous
linear equivalence, and never as an inner product space with its maximum norm.
This implements the fixed graph `(u, delta b)` in TeX 316–336.
-/

noncomputable section
open Manifold Topology
open scoped ContDiff

namespace CriticalEmbedding.Reference

/-- The orthogonal identification with the literal finite Euclidean target. -/
def graphCoordinates (m q : ℕ) :
    WithLp 2 (E m × E q) ≃ₗᵢ[ℝ] E (m + q) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin q => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- Concatenation is continuous linear even when the input product is equipped
with its ordinary product topology and norm. -/
def graphConcat (m q : ℕ) : (E m × E q) ≃L[ℝ] E (m + q) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E m) (E q)).symm.trans
    (graphCoordinates m q).toContinuousLinearEquiv

theorem graphConcat_inner {m q : ℕ} (u v : E m) (b c : E q) :
    inner ℝ (graphConcat m q (u, b)) (graphConcat m q (v, c)) =
      inner ℝ u v + inner ℝ b c := by
  change inner ℝ (graphCoordinates m q (WithLp.toLp 2 (u, b)))
    (graphCoordinates m q (WithLp.toLp 2 (v, c))) = _
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

theorem graphConcat_norm_sq {m q : ℕ} (u : E m) (b : E q) :
    ‖graphConcat m q (u, b)‖ ^ 2 = ‖u‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using graphConcat_inner u u b b

/-- The horizontal coordinate readout in the same Euclidean target. -/
def graphHorizontal (m q : ℕ) : E (m + q) →L[ℝ] E m :=
  (ContinuousLinearMap.fst ℝ (E m) (E q)).comp (graphConcat m q).symm.toContinuousLinearMap

/-- The height coordinate readout in the same Euclidean target. -/
def graphHeight (m q : ℕ) : E (m + q) →L[ℝ] E q :=
  (ContinuousLinearMap.snd ℝ (E m) (E q)).comp (graphConcat m q).symm.toContinuousLinearMap

@[simp] theorem graphHorizontal_concat {m q : ℕ} (u : E m) (b : E q) :
    graphHorizontal m q (graphConcat m q (u, b)) = u := by
  simp [graphHorizontal]

@[simp] theorem graphHeight_concat {m q : ℕ} (u : E m) (b : E q) :
    graphHeight m q (graphConcat m q (u, b)) = b := by
  simp [graphHeight]

theorem graphHorizontal_norm_le (m q : ℕ) : ‖graphHorizontal m q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  obtain ⟨⟨u, b⟩, rfl⟩ := (graphConcat m q).surjective z
  rw [graphHorizontal_concat, one_mul]
  have h := graphConcat_norm_sq u b
  nlinarith [sq_nonneg ‖b‖, norm_nonneg u, norm_nonneg (graphConcat m q (u, b))]

theorem graphHeight_norm_le (m q : ℕ) : ‖graphHeight m q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  obtain ⟨⟨u, b⟩, rfl⟩ := (graphConcat m q).surjective z
  rw [graphHeight_concat, one_mul]
  have h := graphConcat_norm_sq u b
  nlinarith [sq_nonneg ‖u‖, norm_nonneg b, norm_nonneg (graphConcat m q (u, b))]

/-- The actual horizontal block inclusion is a linear isometry. -/
def graphLeft (m q : ℕ) : E m →ₗᵢ[ℝ] E (m + q) where
  toLinearMap := (graphConcat m q).toLinearMap.comp (LinearMap.inl ℝ (E m) (E q))
  norm_map' u := by
    change ‖graphConcat m q (u, 0)‖ = ‖u‖
    have h := graphConcat_norm_sq u (0 : E q)
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    nlinarith [norm_nonneg (graphConcat m q (u, 0)), norm_nonneg u]

/-- The actual height block inclusion is a linear isometry. -/
def graphRight (m q : ℕ) : E q →ₗᵢ[ℝ] E (m + q) where
  toLinearMap := (graphConcat m q).toLinearMap.comp (LinearMap.inr ℝ (E m) (E q))
  norm_map' b := by
    change ‖graphConcat m q (0, b)‖ = ‖b‖
    have h := graphConcat_norm_sq (0 : E m) b
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    nlinarith [norm_nonneg (graphConcat m q (0, b)), norm_nonneg b]

@[simp] theorem graphLeft_apply {m q : ℕ} (u : E m) :
    graphLeft m q u = graphConcat m q (u, 0) := rfl

@[simp] theorem graphRight_apply {m q : ℕ} (b : E q) :
    graphRight m q b = graphConcat m q (0, b) := rfl

/-- The actual graph has one fixed horizontal map and one fixed height. -/
def referenceGraph {M : Type*} {m q : ℕ} (u : M → E m) (b : M → E q)
    (δ : ℝ) (x : M) : E (m + q) := graphConcat m q (u x, δ • b x)

theorem referenceGraph_eq_sum {M : Type*} {m q : ℕ}
    (u : M → E m) (b : M → E q) (δ : ℝ) :
    referenceGraph u b δ = (graphLeft m q ∘ u) + δ • (graphRight m q ∘ b) := by
  funext x
  change graphConcat m q (u x, δ • b x) =
    graphConcat m q (u x, 0) + δ • graphConcat m q (0, b x)
  rw [← map_smul, ← map_add]
  simp

@[simp] theorem graphHorizontal_referenceGraph {M : Type*} {m q : ℕ}
    (u : M → E m) (b : M → E q) (δ : ℝ) (x : M) :
    graphHorizontal m q (referenceGraph u b δ x) = u x :=
  graphHorizontal_concat _ _

@[simp] theorem graphHeight_referenceGraph {M : Type*} {m q : ℕ}
    (u : M → E m) (b : M → E q) (δ : ℝ) (x : M) :
    graphHeight m q (referenceGraph u b δ x) = δ • b x :=
  graphHeight_concat _ _

/-- Every finite differentiability grade, and smoothness, is preserved by the
same graph construction. -/
theorem contMDiff_referenceGraph {n m q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] {k : WithTop ℕ∞} {u : M → E m} {b : M → E q}
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) k u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) k b) (δ : ℝ) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (m + q)) k (referenceGraph u b δ) := by
  have hδb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) k (fun x => δ • b x) :=
    (δ • ContinuousLinearMap.id ℝ (E q)).contDiff.contMDiff.comp hb
  exact (graphConcat m q).contDiff.contMDiff.comp (hu.prodMk_space hδb)

/-- A nonzero height scale preserves the injectivity of the same graph map. -/
theorem injective_referenceGraph {M : Type*} {m q : ℕ} (u : M → E m)
    {b : M → E q} (hb : Function.Injective b) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (referenceGraph u b δ) := by
  intro x y hxy
  apply hb
  have h := congrArg (graphHeight m q) hxy
  simpa only [graphHeight_referenceGraph, smul_right_inj hδ] using h

/-- The graph of smooth blocks and an injective height is a closed embedding
on any compact source, including an empty or disconnected source. -/
theorem isClosedEmbedding_referenceGraph {n m q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [CompactSpace M] {u : M → E m} {b : M → E q}
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (hinj : Function.Injective b)
    {δ : ℝ} (hδ : δ ≠ 0) : IsClosedEmbedding (referenceGraph u b δ) :=
  (contMDiff_referenceGraph hu hb δ).continuous.isClosedEmbedding
    (injective_referenceGraph u hinj hδ)

/-- The derivative of a fixed linear postcomposition is the actual composed
derivative. The differentiability hypothesis prevents use of the total
derivative's zero value at nondifferentiable points. -/
theorem mvfderiv_linear_postcomp {n a z : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (L : E a →L[ℝ] E z) {u : M → E a} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E a) u x) :
    mvfderiv 𝓘(ℝ, E n) (L ∘ u) x = L.comp (mvfderiv 𝓘(ℝ, E n) u x) := by
  rw [mvfderiv_comp x L.differentiable.differentiableAt.mdifferentiableAt hu,
    mvfderiv_eq_fderiv, L.fderiv]
  rfl

theorem mvfderiv_scale_at {n a : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] {u : M → E a} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E a) u x) (δ : ℝ) :
    mvfderiv 𝓘(ℝ, E n) (δ • u) x = δ • mvfderiv 𝓘(ℝ, E n) u x := by
  have h := mvfderiv_smul (I := 𝓘(ℝ, E n)) (a := fun _ : M => δ)
    (g := u) (x := x) mdifferentiableAt_const hu
  have heq : (fun _ : M => δ) • u = δ • u := by funext y; rfl
  simpa [heq, mvfderiv_const] using h

/-- Exact derivative of the same graph, with no choice of an auxiliary map. -/
theorem mvfderiv_referenceGraph {n m q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] {u : M → E m} {b : M → E q} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x) (δ : ℝ)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x v =
      graphConcat m q (mvfderiv 𝓘(ℝ, E n) u x v,
        δ • mvfderiv 𝓘(ℝ, E n) b x v) := by
  have hleft : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (m + q))
      (graphLeft m q ∘ u) x :=
    (graphLeft m q).toContinuousLinearMap.differentiable.differentiableAt.mdifferentiableAt.comp x hu
  have hright : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (m + q))
      (graphRight m q ∘ b) x :=
    (graphRight m q).toContinuousLinearMap.differentiable.differentiableAt.mdifferentiableAt.comp x hb
  have hscale : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (m + q))
      (δ • (graphRight m q ∘ b)) x :=
    ((δ • ContinuousLinearMap.id ℝ (E (m + q))).differentiable.differentiableAt.mdifferentiableAt).comp x hright
  rw [referenceGraph_eq_sum, mvfderiv_add hleft hscale, mvfderiv_scale_at hright]
  change (mvfderiv 𝓘(ℝ, E n) ((graphLeft m q).toContinuousLinearMap ∘ u) x +
    δ • mvfderiv 𝓘(ℝ, E n) ((graphRight m q).toContinuousLinearMap ∘ b) x) v = _
  rw [mvfderiv_linear_postcomp (graphLeft m q).toContinuousLinearMap hu,
    mvfderiv_linear_postcomp (graphRight m q).toContinuousLinearMap hb]
  change graphConcat m q (_, 0) + δ • graphConcat m q (0, _) = _
  rw [← map_smul, ← map_add]
  simp

/-- The Euclidean block construction adds precisely the reserved height
metric, on all tangent pairs. -/
theorem inducedMetric_referenceGraph {n m q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] {u : M → E m} {b : M → E q} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x) (δ : ℝ)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (referenceGraph u b δ) x v w =
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) u x v w +
        δ ^ 2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w := by
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x v)
    (mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x w) =
      inner ℝ (mvfderiv 𝓘(ℝ, E n) u x v) (mvfderiv 𝓘(ℝ, E n) u x w) +
        δ ^ 2 * inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x w)
  rw [mvfderiv_referenceGraph hu hb, mvfderiv_referenceGraph hu hb,
    graphConcat_inner, real_inner_smul_left, real_inner_smul_right]
  ring

end CriticalEmbedding.Reference
