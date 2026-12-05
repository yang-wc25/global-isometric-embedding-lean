import CriticalEmbedding.SignedPencils.P02.SingularValueContinuity
import Mathlib.Analysis.Normed.Ring.Units

namespace CriticalEmbedding.SignedPencils.P02

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

/-- Evaluate a product of linear factors of an operator in list order. -/
private noncomputable def rootBlock (H : E →L[ℝ] E) (μ : ι → ℝ) :
    List ι → (E →L[ℝ] E)
  | [] => 1
  | i :: l => (H - μ i • 1) * rootBlock H μ l

private def rootWeight (μ : ι → ℝ) (t : ℝ) (l : List ι) :=
  (l.map fun i => t - μ i).prod

private theorem rootWeight_ne_zero_iff (μ : ι → ℝ) (t : ℝ) (l : List ι) :
    rootWeight μ t l ≠ 0 ↔ ∀ i ∈ l, t ≠ μ i := by
  simp [rootWeight, sub_ne_zero]

omit [FiniteDimensional ℝ E] in
private theorem rootBlock_apply (H : E →L[ℝ] E) (μ : ι → ℝ) (l : List ι)
    {v : E} {t : ℝ} (hv : H v = t • v) :
    rootBlock H μ l v = rootWeight μ t l • v := by
  induction l with
  | nil => simp [rootBlock, rootWeight]
  | cons i l ih =>
    change (H - μ i • 1) (rootBlock H μ l v) = _
    rw [ih]
    rw [map_smul]
    simp only [sub_apply, smul_apply, one_apply_eq_self, hv, ← sub_smul,
      smul_smul, rootWeight, List.map_cons, List.prod_cons]
    rw [mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem continuous_rootBlock {X : Type*} [TopologicalSpace X] (H : X → (E →L[ℝ] E))
    (μ : X → ι → ℝ) (hH : Continuous H) (hμ : ∀ i, Continuous (fun x => μ x i)) (l : List ι) :
    Continuous fun x => rootBlock (H x) (μ x) l := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hH.sub ((hμ i).smul continuous_const)).mul ih

/-- The sum of the two cluster factors acts by a nonzero scalar on each
basis eigenvector as soon as the two lists have disjoint eigenvalue sets. -/
theorem unit_of_diagonal_ne_zero {n : ℕ} (b : Basis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (w : Fin n → ℝ) (hM : ∀ i, M (b i) = w i • b i) (hw : ∀ i, w i ≠ 0) : IsUnit M := by
  let N := (b.constr ℝ (fun i => (w i)⁻¹ • b i)).toContinuousLinearMap
  have hN (i : Fin n) : N (b i) = (w i)⁻¹ • b i := b.constr_basis _ _ _
  refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change M (N (b i)) = b i
    simp [hN, hM, smul_smul, hw]
  · apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change N (M (b i)) = b i
    simp [hN, hM, smul_smul, hw]

private def blockWeight (μ : ι → ℝ) (hi lo : List ι) (i : ι) :=
  rootWeight μ (μ i) hi + rootWeight μ (μ i) lo

private theorem blockWeight_ne_zero (μ : ι → ℝ) (hi lo : List ι)
    (hcover : ∀ i, i ∈ hi ∨ i ∈ lo)
    (hsep : ∀ i ∈ hi, ∀ j ∈ lo, μ i ≠ μ j) (i : ι) :
    blockWeight μ hi lo i ≠ 0 := by
  have hroot {l : List ι} (h : i ∈ l) : rootWeight μ (μ i) l = 0 := by
    by_contra he
    exact ((rootWeight_ne_zero_iff ..).mp he _ h) rfl
  rcases hcover i with h | h
  · rw [blockWeight, hroot h, zero_add]
    exact (rootWeight_ne_zero_iff ..).mpr (hsep i h)
  · rw [blockWeight, hroot h, add_zero]
    exact (rootWeight_ne_zero_iff ..).mpr fun k hk => (hsep k hk i h).symm

/-- A basis-independent projector obtained by dividing the high-root factor
by the sum of the high- and low-root factors. The reciprocal exists on the
gap even when eigenvalues coincide within either cluster. -/
noncomputable def clusterProjector (H : E →L[ℝ] E) (μ : ι → ℝ) (hi lo : List ι) : E →L[ℝ] E :=
  Ring.inverse (rootBlock H μ hi + rootBlock H μ lo) * rootBlock H μ hi

private theorem cluster_denominator_isUnit {n : ℕ} (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] E) (μ : Fin n → ℝ) (hi lo : List (Fin n))
    (hb : ∀ i, H (b i) = μ i • b i) (hcover : ∀ i, i ∈ hi ∨ i ∈ lo)
    (hsep : ∀ i ∈ hi, ∀ j ∈ lo, μ i ≠ μ j) :
    IsUnit (rootBlock H μ hi + rootBlock H μ lo) := by
  apply unit_of_diagonal_ne_zero b _ (blockWeight μ hi lo) _ (blockWeight_ne_zero μ hi lo hcover hsep)
  intro i
  simp [add_apply, rootBlock_apply _ _ _ (hb i), blockWeight, add_smul]

theorem clusterProjector_apply_eigenvector {n : ℕ} (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] E) (μ : Fin n → ℝ) (hi lo : List (Fin n))
    (hb : ∀ i, H (b i) = μ i • b i) (hcover : ∀ i, i ∈ hi ∨ i ∈ lo)
    (hsep : ∀ i ∈ hi, ∀ j ∈ lo, μ i ≠ μ j) (i : Fin n) (v : E)
    (hv : H v = μ i • v) :
    clusterProjector H μ hi lo v = if i ∈ hi then 0 else v := by
  have hz {l : List (Fin n)} (h : i ∈ l) : rootBlock H μ l v = 0 := by
    rw [rootBlock_apply _ _ _ hv]
    have hroot : rootWeight μ (μ i) l = 0 := by
      by_contra he
      exact ((rootWeight_ne_zero_iff ..).mp he _ h) rfl
    rw [hroot, zero_smul]
  by_cases h : i ∈ hi
  · change (Ring.inverse (rootBlock H μ hi + rootBlock H μ lo)) (rootBlock H μ hi v) = _
    simp [hz h, h]
  · have hlo := hz ((hcover i).resolve_left h)
    let M := rootBlock H μ hi + rootBlock H μ lo
    have hM : IsUnit M := cluster_denominator_isUnit b H μ hi lo hb hcover hsep
    have hh := congrArg (fun g : E →L[ℝ] E => g v) (Ring.inverse_mul_cancel M hM)
    change Ring.inverse M (M v) = v at hh
    simpa [clusterProjector, M, h, hlo, add_apply] using hh

theorem clusterProjector_apply_basis {n : ℕ} (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] E) (μ : Fin n → ℝ) (hi lo : List (Fin n))
    (hb : ∀ i, H (b i) = μ i • b i) (hcover : ∀ i, i ∈ hi ∨ i ∈ lo)
    (hsep : ∀ i ∈ hi, ∀ j ∈ lo, μ i ≠ μ j) (i : Fin n) :
    clusterProjector H μ hi lo (b i) = if i ∈ hi then 0 else b i :=
  clusterProjector_apply_eigenvector b H μ hi lo hb hcover hsep i (b i) (hb i)

/-- Continuity uses only the ordered eigenvalues and the operator. The
diagonalizing bases may be chosen separately at each parameter. -/
theorem continuous_clusterProjector {X : Type*} [TopologicalSpace X] {n : ℕ}
    (H : X → (E →L[ℝ] E)) (μ : X → Fin n → ℝ) (hi lo : List (Fin n))
    (hH : Continuous H) (hμ : ∀ i, Continuous fun x => μ x i)
    (hb : ∀ x, ∃ b : Basis (Fin n) ℝ E, ∀ i, H x (b i) = μ x i • b i)
    (hcover : ∀ i, i ∈ hi ∨ i ∈ lo)
    (hsep : ∀ x, ∀ i ∈ hi, ∀ j ∈ lo, μ x i ≠ μ x j) :
    Continuous fun x => clusterProjector (H x) (μ x) hi lo := by
  have hhi := continuous_rootBlock H μ hH hμ hi
  have hlo := continuous_rootBlock H μ hH hμ lo
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨b, hb⟩ := hb x
  obtain ⟨u, hu⟩ := cluster_denominator_isUnit b (H x) (μ x) hi lo hb hcover (hsep x)
  have hu' := NormedRing.inverse_continuousAt u
  rw [hu] at hu'
  exact (hu'.comp (f := fun y => rootBlock (H y) (μ y) hi + rootBlock (H y) (μ y) lo) (hhi.add hlo).continuousAt).mul hhi.continuousAt

#print axioms clusterProjector_apply_eigenvector
#print axioms clusterProjector_apply_basis
#print axioms continuous_clusterProjector

end CriticalEmbedding.SignedPencils.P02
