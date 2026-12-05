import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Integral trace of the order-two generator in the pencil obstruction

For the positive and negative virtual summands in TeX 1775–1784, the sign
trace is an integer. The input here consists of actual finite-dimensional
representations; producing the two summands of the Toeplitz index is a
separate analytic theorem.
-/

namespace CriticalEmbedding.SignedPencils.P02

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]


/-- The positive projector of a linear involution over a characteristic-zero field. -/
def involutionPositiveProjector (T : Module.End K V) : Module.End K V :=
  ((2 : K)⁻¹) • (1 + T)

theorem isIdempotent_involutionPositiveProjector (T : Module.End K V) (hT : T ^ 2 = 1) :
    IsIdempotentElem (involutionPositiveProjector T) := by
  have htt : T * T = 1 := by simpa [pow_two] using hT
  have hsq : (1 + T) * (1 + T) = (2 : K) • (1 + T) := by
    simp only [add_mul, mul_add, one_mul, mul_one, htt, two_smul]
    abel
  change (((2 : K)⁻¹) • (1 + T)) * (((2 : K)⁻¹) • (1 + T)) = _
  rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
  unfold involutionPositiveProjector
  congr 1
  field_simp

variable [FiniteDimensional K V]

theorem trace_involution (T : Module.End K V) (hT : T ^ 2 = 1) :
    LinearMap.trace K V T =
      ((2 * (Module.finrank K (involutionPositiveProjector T).range : ℤ) -
        (Module.finrank K V : ℤ) : ℤ) : K) := by
  have hp := LinearMap.IsProj.trace
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr (isIdempotent_involutionPositiveProjector T hT))
  change LinearMap.trace K V (((2 : K)⁻¹) • (1 + T)) =
    (Module.finrank K (involutionPositiveProjector T).range : K) at hp
  rw [map_smul, map_add, LinearMap.trace_one, smul_eq_mul] at hp
  field_simp at hp
  push_cast
  linear_combination hp

/-- Both actual representations may contribute to the virtual index. -/
theorem virtual_trace_involution_isInt
    {G W : Type*} [Monoid G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : G →* Module.End K V) (σ : G →* Module.End K W) (g : G) (hg : g ^ 2 = 1) :
    ∃ a : ℤ, LinearMap.trace K V (ρ g) - LinearMap.trace K W (σ g) = (a : K) := by
  have hr : (ρ g) ^ 2 = 1 := by rw [← map_pow, hg, map_one]
  have hs : (σ g) ^ 2 = 1 := by rw [← map_pow, hg, map_one]
  rw [trace_involution (ρ g) hr, trace_involution (σ g) hs, ← Int.cast_sub]
  exact ⟨_, rfl⟩

/-- Evaluating the index relation at the involution forces the divisibility in TeX 1784. -/
theorem two_pow_dvd_of_virtual_trace
    {G W : Type*} [Monoid G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : G →* Module.End K V) (σ : G →* Module.End K W) (g : G) (hg : g ^ 2 = 1)
    (m N : ℕ)
    (htrace : (-2 : K) * (N : K) = (2 : K) ^ (m + 1) *
      (LinearMap.trace K V (ρ g) - LinearMap.trace K W (σ g))) :
    2 ^ m ∣ N := by
  obtain ⟨z, hz⟩ := virtual_trace_involution_isInt ρ σ g hg
  rw [hz] at htrace
  have hi : (-2 : ℤ) * (N : ℤ) = (2 : ℤ) ^ (m + 1) * z := by
    exact_mod_cast htrace
  apply Int.natCast_dvd_natCast.mp
  refine ⟨-z, ?_⟩
  push_cast
  rw [pow_succ] at hi
  have hcancel : (2 : ℤ) * N = 2 * ((2 : ℤ) ^ m * -z) := by
    linear_combination -hi
  omega

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.trace_involution
#print axioms CriticalEmbedding.SignedPencils.P02.virtual_trace_involution_isInt
#print axioms CriticalEmbedding.SignedPencils.P02.two_pow_dvd_of_virtual_trace
