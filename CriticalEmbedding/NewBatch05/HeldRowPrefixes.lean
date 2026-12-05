import CriticalEmbedding.Foundations.Phase1.NestedKernel
import CriticalEmbedding.Foundations.Phase1.BundleHomOperations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Embedding

/-!
# Prefixes of the same named held rows

The finite target maps retain the original row order. Extension by zero is
Mathlib's existing linear isometry. A single coordinate vector in the full
target supplies surjectivity of the next row on the preceding actual kernel.
The nested-kernel identification reuses the published Foundations isometry.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

variable {q j : ℕ}

/-- Restrict a Euclidean row vector to its first named coordinates. -/
def heldPrefixProjection (hj : j ≤ q) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin j =>
      PiLp.proj 2 (fun _ : Fin q => ℝ) (Fin.castLE hj i))

@[simp] theorem heldPrefixProjection_apply (hj : j ≤ q)
    (v : EuclideanSpace ℝ (Fin q)) (i : Fin j) :
    heldPrefixProjection hj v i = v (Fin.castLE hj i) := rfl

/-- Use Mathlib's actual Euclidean extension by zero. -/
def heldPrefixExtension (hj : j ≤ q) :
    EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hj)).toContinuousLinearMap

@[simp] theorem heldPrefixProjection_extension (hj : j ≤ q)
    (v : EuclideanSpace ℝ (Fin j)) :
    heldPrefixProjection hj (heldPrefixExtension hj v) = v := by
  ext i
  change Function.extend (Fin.castLE hj) (fun k => v k) 0 (Fin.castLE hj i) = v i
  exact (Fin.castLE_injective hj).extend_apply _ _ i

theorem heldPrefixProjection_surjective (hj : j ≤ q) :
    Function.Surjective (heldPrefixProjection hj) :=
  fun v => ⟨heldPrefixExtension hj v, heldPrefixProjection_extension hj v⟩

theorem heldPrefixProjection_comp {i : ℕ} (hij : i ≤ j) (hjq : j ≤ q) :
    (heldPrefixProjection hij).comp (heldPrefixProjection hjq) =
      heldPrefixProjection (hij.trans hjq) := by
  ext v k
  rfl

section Fiber

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (H : V →L[ℝ] EuclideanSpace ℝ (Fin q))

/-- The prefix of this same held operator, with no change of source vectors. -/
def heldPrefixRow (hj : j ≤ q) : V →L[ℝ] EuclideanSpace ℝ (Fin j) :=
  (heldPrefixProjection hj).comp H

/-- The next row is the original coordinate with index `j`. -/
def heldNextRow (hj : j < q) : V →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin q => ℝ) ⟨j, hj⟩).comp H

@[simp] theorem heldPrefixRow_apply (hj : j ≤ q) (v : V) (i : Fin j) :
    heldPrefixRow H hj v i = H v (Fin.castLE hj i) := rfl

@[simp] theorem heldNextRow_apply (hj : j < q) (v : V) :
    heldNextRow H hj v = H v ⟨j, hj⟩ := rfl

theorem heldPrefixRow_surjective (hH : Function.Surjective H) (hj : j ≤ q) :
    Function.Surjective (heldPrefixRow H hj) :=
  (heldPrefixProjection_surjective hj).comp hH

theorem mem_heldPrefixRow_ker_iff (hj : j ≤ q) (v : V) :
    v ∈ (heldPrefixRow H hj).ker ↔
      ∀ i : Fin j, H v (Fin.castLE hj i) = 0 := by
  change heldPrefixProjection hj (H v) = 0 ↔ _
  constructor
  · intro h i
    exact congrArg (fun w : EuclideanSpace ℝ (Fin j) => w i) h
  · intro h
    ext i
    exact h i

/-- A singleton in the original full target proves the residual row is onto. -/
theorem heldNextRow_on_prefix_surjective (hH : Function.Surjective H) (hj : j < q) :
    Function.Surjective ((heldNextRow H hj).domRestrict
      (heldPrefixRow H (Nat.le_of_lt hj)).ker) := by
  intro a
  obtain ⟨v, hv⟩ := hH (PiLp.single 2 ⟨j, hj⟩ a)
  have hk : v ∈ (heldPrefixRow H (Nat.le_of_lt hj)).ker := by
    apply (mem_heldPrefixRow_ker_iff H _ v).mpr
    intro i
    rw [hv]
    apply PiLp.single_eq_of_ne
    intro hi
    have he := congrArg Fin.val hi
    exact (Nat.ne_of_lt i.isLt) he
  refine ⟨⟨v, hk⟩, ?_⟩
  change H v ⟨j, hj⟩ = a
  rw [hv, PiLp.single_eq_same]

/-- The next prefix kernel consists of the same vectors satisfying the
preceding rows and the one next row. -/
theorem heldPrefixRow_succ_ker (hj : j < q) :
    (heldPrefixRow H (Nat.le_of_lt hj)).ker ⊓ (heldNextRow H hj).ker =
      (heldPrefixRow H (Nat.succ_le_of_lt hj)).ker := by
  ext v
  change (v ∈ (heldPrefixRow H (Nat.le_of_lt hj)).ker ∧
    v ∈ (heldNextRow H hj).ker) ↔ v ∈ (heldPrefixRow H (Nat.succ_le_of_lt hj)).ker
  rw [mem_heldPrefixRow_ker_iff, mem_heldPrefixRow_ker_iff]
  change ((∀ i : Fin j, H v (Fin.castLE (Nat.le_of_lt hj) i) = 0) ∧
      H v ⟨j, hj⟩ = 0) ↔
    ∀ i : Fin (j + 1), H v (Fin.castLE (Nat.succ_le_of_lt hj) i) = 0
  constructor
  · rintro ⟨hp, hr⟩ i
    by_cases hi : i.val < j
    · exact hp ⟨i.val, hi⟩
    · have he : Fin.castLE (Nat.succ_le_of_lt hj) i = ⟨j, hj⟩ := by
        apply Fin.ext
        change i.val = j
        have := i.isLt
        omega
      simpa only [he] using hr
  · intro h
    exact ⟨fun i => h i.castSucc, h (Fin.last j)⟩

/-- Reuse the canonical nested-kernel isometry, followed only by equality
of the actual ambient submodules. -/
def heldPrefixNestedIsometry (hj : j < q) :
    ((heldNextRow H hj).domRestrict (heldPrefixRow H (Nat.le_of_lt hj)).ker).ker ≃ₗᵢ[ℝ]
      (heldPrefixRow H (Nat.succ_le_of_lt hj)).ker :=
  (Phase1.nestedKernelIsometry (heldPrefixRow H (Nat.le_of_lt hj))
    (heldNextRow H hj)).trans (LinearIsometryEquiv.ofEq _ _ (by
      rw [ContinuousLinearMap.ker_prod]
      exact heldPrefixRow_succ_ker H hj))

@[simp] theorem heldPrefixNestedIsometry_coe (hj : j < q)
    (v : ((heldNextRow H hj).domRestrict (heldPrefixRow H (Nat.le_of_lt hj)).ker).ker) :
    (heldPrefixNestedIsometry H hj v : V) = v.val.val := rfl

@[simp] theorem heldPrefixRow_zero : heldPrefixRow H (Nat.zero_le q) = 0 := by
  ext v i
  exact Fin.elim0 i

@[simp] theorem heldPrefixRow_zero_ker : (heldPrefixRow H (Nat.zero_le q)).ker = ⊤ := by
  rw [heldPrefixRow_zero]
  exact LinearMap.ker_zero

@[simp] theorem heldPrefixRow_full : heldPrefixRow H (Nat.le_refl q) = H := by
  ext v i
  rfl

@[simp] theorem heldPrefixRow_full_ker : (heldPrefixRow H (Nat.le_refl q)).ker = H.ker := by
  rw [heldPrefixRow_full]

end Fiber

section Smooth

variable {G HB B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (H : (x : B) → V x →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin q))) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin q)) x (H x)))

include hH

private theorem contMDiff_fixed_row_postcomp {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : EuclideanSpace ℝ (Fin q) →L[ℝ] K) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] K)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] K) x (P.comp (H x))) := by
  apply Phase1.contMDiff_bundle_comp (S := F) (T := EuclideanSpace ℝ (Fin q))
    (U := K) H (fun _ => P) hH
  intro x
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using
    (contMDiffAt_const : ContMDiffAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin q) →L[ℝ] K) ∞ (fun _ : B => P) x)

/-- Prefixing the same smooth held Hom section preserves its actual bundle
smoothness, including a zero-length prefix. -/
theorem contMDiff_heldPrefixRow (hj : j ≤ q) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin j))) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin j)) x
        (heldPrefixRow (H x) hj)) :=
  contMDiff_fixed_row_postcomp H hH (heldPrefixProjection hj)

/-- The next named row is smooth for the same original source bundle. -/
theorem contMDiff_heldNextRow (hj : j < q) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] ℝ) x (heldNextRow (H x) hj)) :=
  contMDiff_fixed_row_postcomp H hH (PiLp.proj 2 (fun _ : Fin q => ℝ) ⟨j, hj⟩)

end Smooth

#print axioms heldPrefixProjection
#print axioms heldPrefixProjection_apply
#print axioms heldPrefixExtension
#print axioms heldPrefixProjection_extension
#print axioms heldPrefixProjection_surjective
#print axioms heldPrefixProjection_comp
#print axioms heldPrefixRow
#print axioms heldNextRow
#print axioms heldPrefixRow_apply
#print axioms heldNextRow_apply
#print axioms heldPrefixRow_surjective
#print axioms mem_heldPrefixRow_ker_iff
#print axioms heldNextRow_on_prefix_surjective
#print axioms heldPrefixRow_succ_ker
#print axioms heldPrefixNestedIsometry
#print axioms heldPrefixNestedIsometry_coe
#print axioms heldPrefixRow_zero
#print axioms heldPrefixRow_zero_ker
#print axioms heldPrefixRow_full
#print axioms heldPrefixRow_full_ker
#print axioms contMDiff_heldPrefixRow
#print axioms contMDiff_heldNextRow

end CriticalEmbedding.NewBatch05
