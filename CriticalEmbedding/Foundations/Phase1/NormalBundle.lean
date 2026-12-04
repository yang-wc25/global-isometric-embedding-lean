import CriticalEmbedding.Foundations.Phase1.BundleKernel
import CriticalEmbedding.Foundations.Phase1.BundleSmooth
import GlobalEmbedding.Paper.NormalSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The Euclidean normal row of an actual immersion. Its source is the
ambient Euclidean bundle and its target is the true cotangent bundle. The
normal is obtained as the orthogonal complement of the range of the same
map's manifold derivative. -/

noncomputable section
open Bundle Manifold Filter Set GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin N)

private local instance realTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance realTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- The Euclidean tangent space is canonically identified with the ambient
vector space, so this is a map on the original tangent fiber. -/
def ambientMfderiv (F : M → A) (x : M) : TangentSpace I x →L[ℝ] A :=
  (tangentSpaceCastModel 𝓘(ℝ, A) (F x)).toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, A) F x)

/-- The actual normal equation is the transpose of the immersion derivative
after applying the Euclidean Riesz map in the ambient space. -/
def immersionNormalRow (F : M → A) (x : M) : A →L[ℝ] StrongDual ℝ (TangentSpace I x) :=
  (ContinuousLinearMap.precomp ℝ (ambientMfderiv (I := I) F x)).comp
    (InnerProductSpace.toDual ℝ A).toContinuousLinearMap

@[simp] theorem immersionNormalRow_apply (F : M → A) (x : M) (v : A) (w : TangentSpace I x) :
    immersionNormalRow (I := I) F x v w = inner ℝ v (ambientMfderiv (I := I) F x w) := rfl

/-- This kernel is the original normal space, as an equality of submodules
in the Euclidean fiber. It is valid even where the map fails to immerse. -/
theorem immersionNormalRow_ker (F : M → A) (x : M) :
    (immersionNormalRow (I := I) F x).ker = normalSpace (I := I) F x := by
  ext v
  change immersionNormalRow (I := I) F x v = 0 ↔ v ∈ (ambientMfderiv (I := I) F x).toLinearMap.rangeᗮ
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hv z hz
    obtain ⟨w, rfl⟩ := hz
    exact congrArg (fun a : StrongDual ℝ (TangentSpace I x) ↦ a w) hv
  · intro hv
    ext w
    exact hv _ ⟨w, rfl⟩

/-- Injectivity of the manifold derivative implies surjectivity onto every
actual tangent covector, by algebraic extension followed by Euclidean Riesz. -/
theorem immersionNormalRow_surjective (F : M → A) (x : M)
    (hi : Function.Injective (mfderiv I 𝓘(ℝ, A) F x)) :
    Function.Surjective (immersionNormalRow (I := I) F x) := by
  intro f
  let D := ambientMfderiv (I := I) F x
  have hinj : Function.Injective D :=
    (tangentSpaceCastModel 𝓘(ℝ, A) (F x)).injective.comp hi
  obtain ⟨a, ha⟩ := LinearMap.dualMap_surjective_of_injective (f := D.toLinearMap) hinj f.toLinearMap
  let aL : StrongDual ℝ A := LinearMap.toContinuousLinearMap a
  refine ⟨(InnerProductSpace.toDual ℝ A).symm aL, ?_⟩
  ext w
  change inner ℝ ((InnerProductSpace.toDual ℝ A).symm aL) (D w) = f w
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.congr_fun ha w

/-- The transposed differential is smooth in the actual cotangent Hom
bundle. Neither a tangent frame nor a normal frame is required globally. -/
theorem contMDiff_immersionNormalRow (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F) :
    ContMDiff I (I.prod 𝓘(ℝ, A →L[ℝ] StrongDual ℝ E)) ∞
      (fun x ↦ TotalSpace.mk' (A →L[ℝ] StrongDual ℝ E)
        (E := fun y : M ↦ A →L[ℝ] StrongDual ℝ (TangentSpace I y)) x (immersionNormalRow (I := I) F x)) := by
  intro x₀
  let t := trivializationAt E (TangentSpace I) x₀
  have ht : x₀ ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let D := inTangentCoordinates I 𝓘(ℝ, A) id F (mfderiv I 𝓘(ℝ, A) F) x₀
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] A) ∞ D x₀ := (hF x₀).mfderiv_const (by simp)
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (manifold_finite_operator_smooth_iff _ x₀).mpr
  intro v
  apply (manifold_finite_operator_smooth_iff _ x₀).mpr
  intro w
  have hs : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ v (D x w)) x₀ :=
    (innerSL ℝ v).contMDiff.contMDiffAt.comp x₀ (hD.clm_apply contMDiffAt_const)
  apply hs.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds ht] with x hx
  rw [inCoordinates_apply_eq₂ (F₁ := A) (E₁ := Bundle.Trivial M A) (F₂ := E) (E₂ := TangentSpace I)
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (Set.mem_univ x) hx (Set.mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, Trivial.trivialization_symm_apply, LinearMap.id_apply,
    immersionNormalRow_apply, D, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space,
    id_eq]
  change inner ℝ v ((ambientMfderiv (I := I) F x) (t.symm x w)) =
    inner ℝ v ((ambientMfderiv (I := I) F x) (t.symmL ℝ x w))
  rw [t.symmL_apply hx]

/-- Use the dual of the fixed Hilbert model on cotangent charts. The Riesz
isometry preserves the original strong-dual norm. -/
private local instance dualModelInner : InnerProductSpace ℝ (StrongDual ℝ E) where
  inner a b := inner ℝ ((InnerProductSpace.toDual ℝ E).symm a) ((InnerProductSpace.toDual ℝ E).symm b)
  add_left a b c := by rw [map_add, inner_add_left]
  smul_left a b r := by simp [inner_smul_left]
  conj_inner_symm a b := inner_conj_symm _ _
  norm_sq_eq_re_inner a := by rw [inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

private local instance cotangentModelNormed (x : M) : NormedAddCommGroup (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))

private local instance cotangentModelSpace (x : M) : NormedSpace ℝ (StrongDual ℝ (TangentSpace I x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))

private def transportNormalPrebundle {K L : M → Submodule ℝ A} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : K = L)
    (p : VectorPrebundle ℝ Z (fun x ↦ K x)) : VectorPrebundle ℝ Z (fun x ↦ L x) := by
  cases h
  exact p

private theorem transportNormalPrebundle_smooth {K L : M → Submodule ℝ A} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : K = L)
    (p : VectorPrebundle ℝ Z (fun x ↦ K x)) (hp : p.IsContMDiff I ∞) :
    (transportNormalPrebundle h p).IsContMDiff I ∞ := by
  cases h
  exact hp

/-- A prebundle on the literal normal subspaces of the immersion. Each fiber
inherits its existing topology as a Euclidean submodule. -/
def immersionNormalPrebundle (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, A) F x)) :
    VectorPrebundle ℝ (KernelAtlasModel A (StrongDual ℝ E)) (fun x ↦ normalSpace (I := I) F x) :=
  transportNormalPrebundle (funext (immersionNormalRow_ker (I := I) F))
    (bundleKernelPrebundle (I := I) (S := A) (W := StrongDual ℝ E)
      (V := Bundle.Trivial M A) (T := fun x ↦ StrongDual ℝ (TangentSpace I x))
      (L := immersionNormalRow (I := I) F) (contMDiff_immersionNormalRow F hF)
      (fun x ↦ immersionNormalRow_surjective F x (hi x)))

/-- The normal atlas is smooth through the actual tangent/cotangent chart
changes and restricts its charts to the original Euclidean normal fibers. -/
theorem immersionNormalPrebundle_isContMDiff (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, A) F x)) :
    (immersionNormalPrebundle F hF hi).IsContMDiff I ∞ :=
  transportNormalPrebundle_smooth _ _
    (bundleKernelPrebundle_isContMDiff (I := I) (S := A) (W := StrongDual ℝ E)
      (V := Bundle.Trivial M A) (T := fun x ↦ StrongDual ℝ (TangentSpace I x))
      (L := immersionNormalRow (I := I) F) (contMDiff_immersionNormalRow F hF)
      (fun x ↦ immersionNormalRow_surjective F x (hi x)))

/-- The cotangent model inner product obtained by the Euclidean Riesz isometry.
This gives downstream lemmas the same Hilbert model used in the normal atlas. -/
abbrev normalCotangentModelInner : InnerProductSpace ℝ (StrongDual ℝ E) := dualModelInner

private theorem transportNormalPrebundle_property {K L : M → Submodule ℝ A} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (h : K = L) (p : VectorPrebundle ℝ Z (fun x ↦ K x))
    (P : (K : M → Submodule ℝ A) → VectorPrebundle ℝ Z (fun x ↦ K x) → Prop) (hp : P K p) :
    P L (transportNormalPrebundle h p) := by
  cases h
  exact hp

/-- To prove a property of the actual normal atlas and its fibers, it suffices
to prove it on the kernel atlas of the same immersion's transposed derivative. -/
theorem immersionNormalPrebundle_induction (F : M → A) (hF : ContMDiff I 𝓘(ℝ, A) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, A) F x))
    (P : (K : M → Submodule ℝ A) → VectorPrebundle ℝ (KernelAtlasModel A (StrongDual ℝ E))
      (fun x ↦ K x) → Prop)
    (hP : P (fun x ↦ (immersionNormalRow (I := I) F x).ker)
      (bundleKernelPrebundle (I := I) (S := A) (W := StrongDual ℝ E)
        (V := Bundle.Trivial M A) (T := fun x ↦ StrongDual ℝ (TangentSpace I x))
        (L := immersionNormalRow (I := I) F) (contMDiff_immersionNormalRow F hF)
        (fun x ↦ immersionNormalRow_surjective F x (hi x)))) :
    P (normalSpace (I := I) F) (immersionNormalPrebundle F hF hi) :=
  transportNormalPrebundle_property _ _ P hP

end CriticalEmbedding.Phase1
