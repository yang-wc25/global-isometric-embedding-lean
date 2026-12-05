import CriticalEmbedding.NewBatch01.FiniteJet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite scalar tests for regularity of the actual symmetric coefficients. -/

noncomputable section

open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- The regularity of the coefficient functional of a pulled-back quadratic
family is equivalent to regularity on each axis and each unordered pair of
distinct axes. The linear map into the physical space can be degenerate. -/
theorem contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings
    {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommMonoid H] [Module ℝ H] {m : ℕ} {n : ℕ∞ω}
    (G : P → QuadraticForm ℝ H) (T : (Fin m → ℝ) →ₗ[ℝ] H) {O : Set P} :
    let b := fun i : Fin m => T (Pi.single i 1)
    ContDiffOn ℝ n (fun p => quadraticCoefficientFunctional ((G p).comp T)) O ↔
      (∀ i, ContDiffOn ℝ n (fun p => G p (b i)) O) ∧
      (∀ i j, i < j → ContDiffOn ℝ n (fun p => G p (b i + b j)) O) := by
  let axis (i : Fin m) : Fin m → ℝ := Pi.single i 1
  let b := fun i => T (axis i)
  let q (p : P) : QuadraticForm ℝ (Fin m → ℝ) := (G p).comp T
  constructor
  · intro h
    have hread (v : Fin m → ℝ) : ContDiffOn ℝ n (fun p => G p (T v)) O := by
      have hv := ContDiffOn.clm_apply h
        (contDiffOn_const (c := fun ij : Fin m × Fin m => v ij.1 * v ij.2))
      exact hv.congr fun p _ => (quadraticCoefficientFunctional_apply_outer (q p) v).symm
    exact ⟨fun i => hread (axis i), fun i j _ => by
      simpa only [map_add] using hread (axis i + axis j)⟩
  · rintro ⟨hd, hp⟩
    have hdiagonal (i : Fin m) :
        ContDiffOn ℝ n (fun p => (q p).toMatrix' i i) O := by
      apply ContDiffOn.congr (hd i)
      intro p _
      exact (q p).associated_eq_self_apply ℝ (axis i)
    have hupper (i j : Fin m) (hij : i < j) :
        ContDiffOn ℝ n (fun p => (q p).toMatrix' i j) O := by
      have hs : ContDiffOn ℝ n
          (fun p => ⅟(2 : ℝ) • (G p (b i + b j) - G p (b i) - G p (b j))) O :=
        ContDiffOn.const_smul (⅟(2 : ℝ)) (ContDiffOn.sub (ContDiffOn.sub (hp i j hij) (hd i)) (hd j))
      apply hs.congr
      intro p _
      simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, QuadraticMap.associated_apply,
        Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul,
        QuadraticMap.comp_apply, map_add, q, b, axis]
    have hentry (i j : Fin m) : ContDiffOn ℝ n (fun p => (q p).toMatrix' i j) O := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hupper i j hij
      · exact hdiagonal i
      · exact (hupper j i hji).congr fun p _ => ((q p).isSymm_toMatrix'.apply j i)
    unfold quadraticCoefficientFunctional
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hentry i j).smul contDiffOn_const

end CriticalEmbedding.NewBatch01
