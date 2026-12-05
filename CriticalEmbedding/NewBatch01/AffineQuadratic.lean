module

public import CriticalEmbedding.NewBatch01.QuadraticDetection
public import CriticalEmbedding.NewBatch01.LowRankCone
public import Mathlib.Tactic.Linarith

/-!
# Degree-at-most-two tests on the actual Schur cone

The constant, linear and homogeneous quadratic parts of an affine quadratic function
are determined by its restriction to the cone in TeX lines 1959–1965, with all
the additional coordinates unrestricted.
-/

public section

namespace CriticalEmbedding.NewBatch01

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A set containing zero and each two-axis plane detects the three homogeneous parts. -/
theorem affine_parts_eq_zero_of_vanish_on (b : Module.Basis ι ℝ V)
    (S : Set V) (h0 : (0 : V) ∈ S)
    (hplanes : ∀ i j (a t : ℝ), a • b i + t • b j ∈ S)
    (c : ℝ) (L : V →ₗ[ℝ] ℝ) (Q : QuadraticForm ℝ V)
    (hz : ∀ v ∈ S, c + L v + Q v = 0) : c = 0 ∧ L = 0 ∧ Q = 0 := by
  have hc : c = 0 := by simpa using hz 0 h0
  obtain rfl := hc
  have parts (v : V) (hv : v ∈ S) (hn : -v ∈ S) : L v = 0 ∧ Q v = 0 := by
    have hp := hz v hv
    have hm := hz (-v) hn
    simp only [zero_add, map_neg, QuadraticMap.map_neg] at hp hm
    constructor <;> linarith
  have axis (i : ι) : L (b i) = 0 ∧ Q (b i) = 0 := by
    apply parts
    · simpa using hplanes i i 1 0
    · simpa using hplanes i i (-1) 0
  refine ⟨rfl, b.ext (fun i => (axis i).1), quadratic_eq_zero_of_basis_tests b Q
    (fun i => (axis i).2) ?_⟩
  intro i j
  apply (parts (b i + b j) ?_ ?_).2
  · simpa using hplanes i j 1 1
  · simpa [neg_add] using hplanes j i (-1) (-1)

variable {r d : ℕ}

/-- Vanishing on all matrices of rank at most `r - 2`, with arbitrary free coordinates,
forces the entire polynomial of degree at most two to vanish coefficient by coefficient. -/
theorem affine_parts_eq_zero_on_schurCone (hr : 4 ≤ r) (c : ℝ)
    (L : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ)
    (Q : QuadraticForm ℝ (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)))
    (hz : ∀ v ∈ schurCone r d, c + L v + Q v = 0) :
    c = 0 ∧ L = 0 ∧ Q = 0 :=
  affine_parts_eq_zero_of_vanish_on (schurBasis r d) _ (zero_mem_schurCone r d)
    (schurBasis_pair_mem_schurCone hr) c L Q hz

/-- An actual matrix of rank at most `r - 2` detects any nonzero affine quadratic
with its free coordinates included. -/
theorem exists_nonzero_affine_on_schurCone (hr : 4 ≤ r) (c : ℝ)
    (L : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ)
    (Q : QuadraticForm ℝ (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)))
    (hn : ¬ (c = 0 ∧ L = 0 ∧ Q = 0)) :
    ∃ v ∈ schurCone r d, c + L v + Q v ≠ 0 := by
  by_contra! hz
  exact hn (affine_parts_eq_zero_on_schurCone hr c L Q hz)

end CriticalEmbedding.NewBatch01
