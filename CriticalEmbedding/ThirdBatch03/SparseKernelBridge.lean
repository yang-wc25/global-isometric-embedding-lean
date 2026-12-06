import CriticalEmbedding.Incidence.Interfaces
import CriticalEmbedding.Incidence.ShortNullReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! The rectangular rank tests at manuscript lines 363–365 apply to sets of
distinct elementary columns. Restriction to these coordinates embeds the
supported first kernel of the same matrix into the kernel of its submatrix. -/

namespace CriticalEmbedding.ThirdBatch03

open CriticalEmbedding.Incidence
open scoped BigOperators

/-- A loss of at most one on the indicated columns bounds the dimension of the
actual first kernel supported on precisely those allowed coordinates. -/
theorem supportedFirstKernel_finrank_le_one_of_columnRank
    {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (S : Finset ι)
    (h : S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set ι)) ≤ 1 := by
  classical
  let A : Matrix κ S ℝ := P.submatrix id (fun i : S => (i : ι))
  let K := Funded.supportedFirstKernel P (S : Set ι)
  have memKer (u : K) : (fun j : S => (u : ι → ℝ) j) ∈ A.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (∑ j : S, P i (j : ι) * (u : ι → ℝ) j) = 0
    calc
      _ = ∑ j ∈ S, P i j * (u : ι → ℝ) j :=
        Finset.sum_coe_sort S (fun j => P i j * (u : ι → ℝ) j)
      _ = ∑ j : ι, P i j * (u : ι → ℝ) j := by
        apply Finset.sum_subset S.subset_univ
        intro j _ hj
        rw [u.property.2 j hj, mul_zero]
      _ = 0 := congrFun u.property.1 i
  let restrict : K →ₗ[ℝ] A.mulVecLin.ker :=
    { toFun := fun u => ⟨fun j => (u : ι → ℝ) j, memKer u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restrict := by
    intro u v heq
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · exact congrArg (fun w : A.mulVecLin.ker => w.val ⟨j, hj⟩) heq
    · exact (u.property.2 j hj).trans (v.property.2 j hj).symm
  have hle : Module.finrank ℝ K ≤ Module.finrank ℝ A.mulVecLin.ker := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.range restrict).finrank_le
  have hnullity : A.rank + Module.finrank ℝ A.mulVecLin.ker = S.card := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_coe] using
      A.mulVecLin.finrank_range_add_finrank_ker
  change S.card ≤ A.rank + 1 at h
  change Module.finrank ℝ K ≤ 1
  omega

/-- Testing each union of two genuine short supports gives at most one
projective short null direction at the material point. -/
theorem uniqueShortNull_of_columnRanks
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : Matrix (Fin n) ι ℝ) (d : ℕ)
    (h : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ 2 * d →
      S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    UniqueShortNull P d := by
  classical
  intro u v hu hv
  let supp (w : ι → ℝ) := Finset.univ.filter (fun i => w i ≠ 0)
  have memSupp (w : ι → ℝ) {i : ι} : i ∈ supp w ↔ w i ≠ 0 := by simp [supp]
  have memKernel (w : ι → ℝ) (hw : IsShortNull P d w) :
      w ∈ Funded.supportedFirstKernel P (supp w : Set ι) := by
    refine ⟨hw.2.2, ?_⟩
    intro i hi
    by_contra hwi
    exact hi ((memSupp w).mpr hwi)
  have huCard : (supp u).card ≤ d := by simpa only [supp, supportCard] using hu.2.1
  have hvCard : (supp v).card ≤ d := by simpa only [supp, supportCard] using hv.2.1
  let S := supp u ∪ supp v
  have hcard : S.card ≤ 2 * d := by
    have hunion : S.card ≤ (supp u).card + (supp v).card :=
      Finset.card_union_le _ _
    omega
  have hrank : S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1 := by
    by_cases htwo : 2 ≤ S.card
    · exact h S htwo hcard
    · omega
  have hdim := supportedFirstKernel_finrank_le_one_of_columnRank P S hrank
  apply Funded.proportional_of_supported_kernel_union P (supp u : Set ι) (supp v : Set ι)
    u v hu.1 hv.1 (memKernel u hu) (memKernel v hv)
  have hset : (S : Set ι) = (supp u : Set ι) ∪ (supp v : Set ι) := by
    ext i
    exact Finset.mem_union
  rw [← hset]
  exact hdim

end CriticalEmbedding.ThirdBatch03
