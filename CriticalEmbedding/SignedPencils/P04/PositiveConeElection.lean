import CriticalEmbedding.SignedPencils.P04.PolarizationDirections
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! In manuscript line 1952 a maximizing evaluation is moved into the open
positive cone of the symmetric form. The nonzero determinant along a real
line has only finitely many roots, so any nonempty open set suffices. -/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology Polynomial

/-- If one evaluation of three bilinear forms gives independent covectors,
one does so in every nonempty open subset of the real left space. -/
theorem exists_independent_evaluation_in_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Fin 3 → X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hgood : ∃ g, LinearIndependent ℝ (fun i => A i g))
    {U : Set X} (hopen : IsOpen U) (hU : U.Nonempty) :
    ∃ x ∈ U, LinearIndependent ℝ (fun i => A i x) := by
  obtain ⟨g, hg⟩ := hgood
  obtain ⟨x₀, hx₀⟩ := hU
  choose v hv hsep using fun j =>
    exists_separating_direction (fun i => A i g) hg j
  let line (t : ℝ) := x₀ + t • (g - x₀)
  let M (x : X) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => A i x (v j)
  have hMg : M g = 1 := by
    ext i j
    by_cases hij : i = j
    · subst i
      simpa only [M, Matrix.one_apply_eq] using hv j
    · simpa [M, Matrix.one_apply, hij] using hsep j i hij
  let T : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) := fun i j =>
    C (M x₀ i j) + Polynomial.X * C (M (g-x₀) i j)
  have heval (t : ℝ) : T.det.eval t = (M (line t)).det := by
    change (evalRingHom t) T.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (evalRingHom t) (T i j) = _
    simp [T,M,line]
  have hline : line 1 = g := by simp [line]
  have hT : T.det ≠ 0 := by
    intro hz
    have hone := heval 1
    rw [hz, hline, hMg, Matrix.det_one] at hone
    simp only [Polynomial.eval_zero, zero_ne_one] at hone
  have hdet : ∀ᶠ t : ℝ in 𝓝[≠] 0, T.det.eval t ≠ 0 :=
    (eventually_eval_ne_zero_cofinite hT).filter_mono (nhdsNE_le_cofinite 0)
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, line t ∈ U := by
    have hcont : Continuous line := by unfold line; fun_prop
    have h0 : line 0 ∈ U := by simpa [line] using hx₀
    exact (hcont.continuousWithinAt (s := {0}ᶜ) (x := (0 : ℝ))).tendsto.eventually (hopen.mem_nhds h0)
  obtain ⟨t, hnonzero, ht⟩ := (hdet.and hnear).exists
  refine ⟨line t, ht, ?_⟩
  let e : (X →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun j => LinearMap.applyₗ (R := ℝ) (v j)
  apply LinearIndependent.of_comp e
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := M (line t)) (fun hz => hnonzero ((heval t).trans hz))

/-- A nonempty positive cone of a real bilinear form meets the independent
evaluations. Symmetry is allowed and the rank of the positive subspace is used
only to obtain its nonemptiness at this step. -/
theorem exists_independent_positive_evaluation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Fin 3 → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (S : X →L[ℝ] X →L[ℝ] ℝ)
    (hgood : ∃ g, LinearIndependent ℝ (fun i => A i g)) (hpos : ∃ x, 0 < S x x) :
    ∃ x, 0 < S x x ∧ LinearIndependent ℝ (fun i => A i x) := by
  have hcont : Continuous (fun x : X => S x x) := S.continuous.clm_apply continuous_id
  exact exists_independent_evaluation_in_open A hgood (isOpen_lt continuous_const hcont) hpos

#print axioms exists_independent_positive_evaluation
#print axioms exists_independent_evaluation_in_open

end CriticalEmbedding.SignedPencils.P04
