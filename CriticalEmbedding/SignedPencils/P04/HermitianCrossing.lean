import CriticalEmbedding.SignedPencils.P04.PositiveConeElection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The left plane and normalized transverse Hermitian crossing in manuscript
line 1952. Four covectors are restricted directly to the given positive
subspace, so there is no requirement that the already chosen independent
evaluation vector belongs to that subspace. -/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology

/-- Selection of one positive independent evaluation and the two real crossing
directions on the same left space. -/
theorem exists_positive_crossing_frame
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Fin 3 → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (S : X →L[ℝ] X →L[ℝ] ℝ)
    (P : Submodule ℝ X) [FiniteDimensional ℝ P] (hd : 5 ≤ Module.finrank ℝ P)
    (hP : ∀ x : X, x ∈ P → x ≠ 0 → 0 < S x x)
    (hgood : ∃ g, LinearIndependent ℝ (fun i => A i g)) :
    ∃ a c₀ c₁ : X, LinearIndependent ℝ (fun i => A i a) ∧
      0 < S a a ∧ c₀ ∈ P ∧ 0 < S c₀ c₀ ∧ S a c₀ = 0 ∧
      ∀ t : ℝ, A 0 a (c₀+t • c₁) = 0 ∧ A 1 a (c₀+t • c₁) = 0 ∧
        A 2 a (c₀+t • c₁) = t := by
  have hdim : 0 < Module.finrank ℝ P := by omega
  have : Nontrivial P := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨y,hy⟩ := exists_ne (0 : P)
  have hy' : (y : X) ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨a,ha,hi⟩ := exists_independent_positive_evaluation A S hgood
    ⟨(y : X), hP y y.property hy'⟩
  let L : Fin 4 → X →ₗ[ℝ] ℝ := Fin.lastCases (S a).toLinearMap (fun i => A i a)
  obtain ⟨c₀, hmem, hne, hzero⟩ := exists_common_null_direction P hd L
  have hfirst (i : Fin 3) : A i a c₀ = 0 := by simpa [L] using hzero i.castSucc
  have hlast : S a c₀ = 0 := by
    have h := hzero (Fin.last 3)
    dsimp only [L] at h
    rw [Fin.lastCases_last] at h
    exact h
  obtain ⟨c₁, hline⟩ := exists_normalized_crossing_direction (fun i => A i a) hi c₀ hfirst
  exact ⟨a, c₀, c₁, hi, ha, hmem, hP c₀ hmem hne, hlast, hline⟩

/-- For a Hermitian block with first diagonal `u`, second diagonal
`v+w t+y t²`, and off-diagonal `t (b+i)`, this is its real determinant. -/
def crossingDeterminant (u v w y b t : ℝ) : ℝ :=
  u * (v + w * t + y * t ^ 2) - t ^ 2 * (b ^ 2 + 1)

/-- The normalized angular quantity has positive derivative at zero and
the determinant remains strictly positive in a neighborhood. -/
theorem crossingDeterminant_transverse (u v w y b : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (∀ᶠ t in 𝓝 (0 : ℝ), 0 < crossingDeterminant u v w y b t) ∧
    HasDerivAt (fun t : ℝ => 2*t / Real.sqrt (crossingDeterminant u v w y b t))
      (2 / Real.sqrt (u*v)) 0 ∧ 0 < 2 / Real.sqrt (u*v) := by
  let D := crossingDeterminant u v w y b
  have hD : Differentiable ℝ D := by unfold D crossingDeterminant; fun_prop
  have h0 : D 0 = u*v := by simp [D, crossingDeterminant]
  have h0pos : 0 < D 0 := h0 ▸ mul_pos hu hv
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D t :=
    (hD.continuous.continuousAt (x := (0 : ℝ))).eventually (isOpen_Ioi.mem_nhds h0pos)
  have hs := (hD 0).hasDerivAt.sqrt h0pos.ne'
  have hnum : HasDerivAt (fun t : ℝ => 2*t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hd := hnum.div hs (Real.sqrt_pos.mpr h0pos).ne'
  refine ⟨hnear, ?_, div_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hu hv))⟩
  convert hd using 1
  rw [h0]
  field_simp [(Real.sqrt_pos.mpr (mul_pos hu hv)).ne'] <;> ring

#print axioms exists_positive_crossing_frame
#print axioms crossingDeterminant_transverse

end CriticalEmbedding.SignedPencils.P04
