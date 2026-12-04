import CriticalEmbedding.Foundations.Phase1.ProjectionDerivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Orthogonal kernel projection in an arbitrary metric frame

The core model norm supplies the topology. Orthogonality is defined by the chosen
positive Riesz map. Taking the transpose of the row uses the strong dual of its
target, so no inner product on that target occurs in the formula (TeX 25, 1939).
-/

noncomputable section
open Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The transpose of a row operator takes a covector to its composition with the row. -/
def metricRowTranspose (B : V →L[ℝ] W) : StrongDual ℝ W →L[ℝ] StrongDual ℝ V :=
  ContinuousLinearMap.precomp ℝ B

/-- The Gram operator for the chosen metric. Its domain is the dual of the row target. -/
def metricRowGram (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) : StrongDual ℝ W →L[ℝ] W :=
  B.comp (A.symm.toContinuousLinearMap.comp (metricRowTranspose B))

/-- A surjective row and a positive metric give a Gram operator with trivial kernel. -/
theorem metricRowGram_injective (A : V ≃L[ℝ] StrongDual ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    Function.Injective (metricRowGram A B) := by
  apply (injective_iff_map_eq_zero (metricRowGram A B)).mpr
  intro f hf
  let v := A.symm (metricRowTranspose B f)
  have hB : B v = 0 := hf
  have hR : A v = metricRowTranspose B f := A.apply_symm_apply _
  have hv : v = 0 := by
    by_contra hv
    have hz : A v v = 0 := by
      rw [hR]
      change f (B v) = 0
      rw [hB, map_zero]
    exact (ne_of_gt (hpos v hv)) hz
  have hT : metricRowTranspose B f = 0 := by rw [← hR, hv, map_zero]
  ext w
  obtain ⟨z, rfl⟩ := hs w
  exact congrArg (fun l : StrongDual ℝ V => l z) hT

/-- In finite row dimension the weighted Gram map is invertible. -/
theorem metricRowGram_isInvertible [FiniteDimensional ℝ W] (A : V ≃L[ℝ] StrongDual ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    (metricRowGram A B).IsInvertible := by
  have he : Module.finrank ℝ (StrongDual ℝ W) = Module.finrank ℝ W := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ W) :=
        (LinearMap.toContinuousLinearMap : Module.Dual ℝ W ≃ₗ[ℝ] StrongDual ℝ W).symm.finrank_eq
      _ = _ := Subspace.dual_finrank_eq
  let e := (metricRowGram A B).toLinearMap.linearEquivOfInjective (metricRowGram_injective A hpos B hs) he
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The metric-weighted projection in an arbitrary continuous linear choice of coordinates. -/
def metricKernelProjection (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V -
    A.symm.toContinuousLinearMap.comp ((metricRowTranspose B).comp ((metricRowGram A B).inverse.comp B))

theorem metricKernelProjection_mem [FiniteDimensional ℝ W] (A : V ≃L[ℝ] StrongDual ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (B : V →L[ℝ] W) (hs : Function.Surjective B) (v : V) :
    metricKernelProjection A B v ∈ B.ker := by
  change B (v - A.symm (metricRowTranspose B ((metricRowGram A B).inverse (B v)))) = 0
  rw [map_sub]
  change B v - (metricRowGram A B) ((metricRowGram A B).inverse (B v)) = 0
  rw [(metricRowGram_isInvertible A hpos B hs).self_apply_inverse, sub_self]

theorem metricKernelProjection_orthogonal (A : V ≃L[ℝ] StrongDual ℝ V)
    (B : V →L[ℝ] W) (v q : V) (hq : q ∈ B.ker) :
    A (v - metricKernelProjection A B v) q = 0 := by
  change A (v - (v - A.symm (metricRowTranspose B ((metricRowGram A B).inverse (B v))))) q = 0
  rw [sub_sub_cancel, A.apply_symm_apply]
  change (metricRowGram A B).inverse (B v) (B q) = 0
  rw [show B q = 0 from hq, map_zero]

theorem metricKernelProjection_of_mem (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) (q : V)
    (hq : q ∈ B.ker) : metricKernelProjection A B q = q := by
  change q - A.symm (metricRowTranspose B ((metricRowGram A B).inverse (B q))) = q
  rw [show B q = 0 from hq, map_zero, map_zero, map_zero, sub_zero]

/-- Kernel membership and the metric-orthogonality of the residual uniquely determine the projection. -/
theorem metricKernelProjection_unique [FiniteDimensional ℝ W] (A : V ≃L[ℝ] StrongDual ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (B : V →L[ℝ] W) (hs : Function.Surjective B)
    (v w : V) (hw : w ∈ B.ker) (ho : ∀ q ∈ B.ker, A (v - w) q = 0) :
    w = metricKernelProjection A B v := by
  let p := metricKernelProjection A B v
  have hmem : w - p ∈ B.ker := B.ker.sub_mem hw (metricKernelProjection_mem A hpos B hs v)
  have he : w - p = (v - p) - (v - w) := by abel
  have hz : A (w - p) (w - p) = 0 := by
    calc
      _ = A ((v - p) - (v - w)) (w - p) := congrArg (fun t => A t (w - p)) he
      _ = 0 := by rw [map_sub A (v - p) (v - w), ContinuousLinearMap.sub_apply,
        show A (v - p) (w - p) = 0 from metricKernelProjection_orthogonal A B v _ hmem, ho _ hmem, sub_zero]
  apply sub_eq_zero.mp
  by_contra hn
  exact (ne_of_gt (hpos _ hn)) hz

/-- Transport through a general linear chart preserves the *transported* metric projection. -/
theorem metricKernelProjection_change
    {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (A : V ≃L[ℝ] StrongDual ℝ V) (A' : V' ≃L[ℝ] StrongDual ℝ V')
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (hp' : ∀ v : V', v ≠ 0 → 0 < A' v v)
    (B : V →L[ℝ] W) (B' : V' →L[ℝ] W') (hs : Function.Surjective B) (hs' : Function.Surjective B')
    (e : V ≃L[ℝ] V') (d : W ≃L[ℝ] W') (hA : ∀ v w, A' (e v) (e w) = A v w)
    (hB : ∀ v, B' (e v) = d (B v)) (v : V) :
    e (metricKernelProjection A B v) = metricKernelProjection A' B' (e v) := by
  apply metricKernelProjection_unique A' hp' B' hs'
  · change B' (e (metricKernelProjection A B v)) = 0
    rw [hB, show B (metricKernelProjection A B v) = 0 from metricKernelProjection_mem A hpos B hs v, map_zero]
  · intro q hq
    obtain ⟨r, rfl⟩ := e.surjective q
    rw [← map_sub, hA]
    apply metricKernelProjection_orthogonal
    change B r = 0
    apply d.injective
    rw [← hB, map_zero]
    exact hq

/-- The projected operator is smooth on a chart with an arbitrary smooth manifold as its base. -/
theorem contMDiffOn_metricKernelProjection
    {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [CompleteSpace V] [FiniteDimensional ℝ W] {k : ℕ∞ω} {s : Set X}
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContMDiffOn IX 𝓘(ℝ, V →L[ℝ] StrongDual ℝ V) k (fun x => (A x).toContinuousLinearMap) s)
    (hB : ContMDiffOn IX 𝓘(ℝ, V →L[ℝ] W) k B s)
    (hp : ∀ x ∈ s, ∀ v : V, v ≠ 0 → 0 < A x v v) (hs : ∀ x ∈ s, Function.Surjective (B x)) :
    ContMDiffOn IX 𝓘(ℝ, V →L[ℝ] V) k (fun x => metricKernelProjection (A x) (B x)) s := by
  have hT : ContMDiffOn IX 𝓘(ℝ, StrongDual ℝ W →L[ℝ] StrongDual ℝ V) k (fun x => metricRowTranspose (B x)) s := by
    have ht : ContDiff ℝ k (fun b : V →L[ℝ] W => metricRowTranspose b) := by
      apply contDiff_clm_apply_iff.mpr
      intro f
      exact (contDiff_const (c := f)).clm_comp contDiff_id
    exact ht.contMDiff.comp_contMDiffOn hB
  have hS : ContMDiffOn IX 𝓘(ℝ, StrongDual ℝ V →L[ℝ] V) k (fun x => (A x).symm.toContinuousLinearMap) s := by
    intro x hx
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      (contDiffAt_map_inverse (n := k) (A x)).contMDiffAt.comp_contMDiffWithinAt x (hA x hx)
  have hG : ContMDiffOn IX 𝓘(ℝ, StrongDual ℝ W →L[ℝ] W) k (fun x => metricRowGram (A x) (B x)) s :=
    hB.clm_comp (hS.clm_comp hT)
  have hI : ContMDiffOn IX 𝓘(ℝ, W →L[ℝ] StrongDual ℝ W) k (fun x => (metricRowGram (A x) (B x)).inverse) s := by
    intro x hx
    exact (metricRowGram_isInvertible (A x) (hp x hx) (B x) (hs x hx)).contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt x (hG x hx)
  exact contMDiffOn_const.sub (hS.clm_comp (hT.clm_comp (hI.clm_comp hB)))

/-- Smoothness on any parameter domain of the projected operator field, using the varying
Riesz operator and row map. Both inverses are taken in the fixed chart's operator spaces. -/
theorem contDiffOn_metricKernelProjection
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace V] [FiniteDimensional ℝ W] {k : ℕ∞ω} {s : Set X}
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContDiffOn ℝ k (fun x => (A x).toContinuousLinearMap) s) (hB : ContDiffOn ℝ k B s)
    (hp : ∀ x ∈ s, ∀ v : V, v ≠ 0 → 0 < A x v v) (hs : ∀ x ∈ s, Function.Surjective (B x)) :
    ContDiffOn ℝ k (fun x => metricKernelProjection (A x) (B x)) s :=
  (contMDiffOn_metricKernelProjection A B hA.contMDiffOn hB.contMDiffOn hp hs).contDiffOn

/-- The weighted right inverse of the row. -/
def metricRowRightInverse (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) : W →L[ℝ] V :=
  A.symm.toContinuousLinearMap.comp ((metricRowTranspose B).comp (metricRowGram A B).inverse)

theorem metricRowRightInverse_rightInverse [FiniteDimensional ℝ W] (A : V ≃L[ℝ] StrongDual ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    Function.RightInverse (metricRowRightInverse A B) B := by
  intro w
  exact (metricRowGram_isInvertible A hpos B hs).self_apply_inverse w

/-- On the kernel the derivative of the true weighted projection only sees the derivative
of the row. The Riesz map may vary freely and smoothly in this statement (TeX 1939). -/
theorem fderiv_metricKernelProjection_apply_of_mem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace V] [FiniteDimensional ℝ W]
    {s : Set X} (hopen : IsOpen s) (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContDiffOn ℝ 1 (fun x => (A x).toContinuousLinearMap) s) (hB : ContDiffOn ℝ 1 B s)
    (hp : ∀ x ∈ s, ∀ v : V, v ≠ 0 → 0 < A x v v) (hs : ∀ x ∈ s, Function.Surjective (B x))
    {x : X} (hx : x ∈ s) (k : X) (q : V) (hq : q ∈ (B x).ker) :
    fderiv ℝ (fun y => metricKernelProjection (A y) (B y)) x k q =
      -metricRowRightInverse (A x) (B x) (fderiv ℝ B x k q) := by
  let P := fun y => metricKernelProjection (A y) (B y)
  have hdP : DifferentiableAt ℝ P x :=
    ((contDiffOn_metricKernelProjection A B hA hB hp hs).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
  have hdB : DifferentiableAt ℝ B x := (hB.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
  refine fderiv_projection_apply_of_local_splitting P B (metricRowRightInverse (A x) (B x)) hdP hdB ?_ ?_ ?_ k q hq
  · filter_upwards [hopen.mem_nhds hx] with y hy
    ext v
    exact metricKernelProjection_of_mem (A y) (B y) (P y v) (metricKernelProjection_mem (A y) (hp y hy) (B y) (hs y hy) v)
  · filter_upwards [hopen.mem_nhds hx] with y hy
    ext v
    exact metricKernelProjection_mem (A y) (hp y hy) (B y) (hs y hy) v
  · rfl

/-- In Hilbert coordinates realizing the chosen form, the formula is the literal Mathlib projection. -/
theorem metricKernelProjection_eq_starProjection
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ W] (A : S ≃L[ℝ] StrongDual ℝ S) (hA : ∀ x y : S, A x y = inner ℝ x y)
    (B : S →L[ℝ] W) (hs : Function.Surjective B) :
    metricKernelProjection A B = B.ker.starProjection := by
  have hpos (x : S) (hx : x ≠ 0) : 0 < A x x := by rw [hA]; exact real_inner_self_pos.mpr hx
  ext x
  symm
  apply B.ker.eq_starProjection_of_mem_of_inner_eq_zero (metricKernelProjection_mem A hpos B hs x)
  intro q hq
  rw [← hA]
  exact metricKernelProjection_orthogonal A B x q hq

end CriticalEmbedding.Phase1
