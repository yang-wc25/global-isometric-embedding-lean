import CriticalEmbedding.NewBatch05.TorusPolynomialDensity
import Mathlib.Topology.PartitionOfUnity

/-! # Finite sampling with trigonometric weights on the physical angular torus -/

noncomputable section

universe u

open CriticalEmbedding.Installation.TerminalHaar
open scoped BigOperators

namespace CriticalEmbedding.NewBatch05

/-- Choose physical sample angles and trigonometric weights before the target
space, the query angle, and the sampled vectors. A common norm bound and a
variation bound on the active balls control the resulting approximation. -/
theorem exists_torusPolynomial_sampling
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (θ : AngularTorus P) (v : Fin m → E) (w : E),
        (∀ j, ‖v j‖ ≤ M) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε := by
  classical
  let : CompactSpace Real.Angle := CriticalEmbedding.Installation.TerminalHaar.compactAngle
  let X := AngularTorus P
  let U : X → Set X := fun a => Metric.ball a δ
  have hU : (Set.univ : Set X) ⊆ ⋃ a : X, U a := by
    intro θ _
    exact Set.mem_iUnion.mpr ⟨θ, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) hU
  let m := s.card
  let e : ↥s ≃ Fin m := s.equivFin
  let τ : Fin m → X := fun j => (e.symm j).val
  have hcover : (Set.univ : Set X) ⊆ ⋃ j : Fin m, Metric.ball (τ j) δ := by
    intro θ hθ
    obtain ⟨a, ha, hθa⟩ := Set.mem_iUnion₂.mp (hs hθ)
    refine Set.mem_iUnion.mpr ⟨e ⟨a, ha⟩, ?_⟩
    simpa only [τ, Equiv.symm_apply_apply, U] using hθa
  obtain ⟨ρ, hsupport, hone, hbounds, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact
      (s := fun j : Fin m => Metric.ball (τ j) δ)
      (fun _ => Metric.isOpen_ball) isCompact_univ hcover
  let r : ℝ := m
  let η := ε / (4 * (r + 1) * (M + 1))
  have hr : 0 ≤ r := Nat.cast_nonneg m
  have hr1 : 0 < r + 1 := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hη : 0 < η := by dsimp only [η]; positivity
  choose p hp using fun j : Fin m => exists_torusPolynomial_uniform_approximation (ρ j) η hη
  refine ⟨m, τ, p, ?_⟩
  intro E _ _ θ v w hv hnear
  let a : Fin m → ℝ := fun j => ρ j θ
  let b : Fin m → ℝ := fun j => torusPolynomial (p j) θ
  let A := ∑ j, a j • v j
  let B := ∑ j, b j • v j
  have ha (j : Fin m) : 0 ≤ a j := (hbounds j θ).1
  have hsum : ∑ j, a j = 1 := by
    simpa only [a, Finset.sum_apply, Pi.one_apply] using hone (Set.mem_univ θ)
  have hactive (j : Fin m) (hj : a j ≠ 0) : dist (τ j) θ < δ :=
    Metric.mem_ball'.mp (hsupport j
      (subset_tsupport (ρ j) (show θ ∈ Function.support (ρ j) from hj)))
  have hlocal (j : Fin m) : ‖a j • (v j - w)‖ ≤ a j * (ε / 2) := by
    by_cases hj : a j = 0
    · simp [hj]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha j)]
    exact mul_le_mul_of_nonneg_left (hnear j (hactive j hj)) (ha j)
  have hpartition : ‖A - w‖ ≤ ε / 2 := calc
    ‖A - w‖ = ‖∑ j, a j • (v j - w)‖ := by
      simp only [A, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    _ ≤ ∑ j, ‖a j • (v j - w)‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ j, a j * (ε / 2) := Finset.sum_le_sum fun j _ => hlocal j
    _ = ε / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hsubstitution (j : Fin m) : ‖(b j - a j) • v j‖ ≤ η * M := calc
    ‖(b j - a j) • v j‖ = |b j - a j| * ‖v j‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ η * ‖v j‖ := mul_le_mul_of_nonneg_right (hp j θ).le (norm_nonneg _)
    _ ≤ η * M := mul_le_mul_of_nonneg_left (hv j) hη.le
  have hbudget : r * (η * M) ≤ ε / 4 := by
    have hratio : r * M / ((r + 1) * (M + 1)) ≤ 1 :=
      (div_le_one₀ (mul_pos hr1 hM1)).2 (by nlinarith)
    calc
      r * (η * M) = r * M / ((r + 1) * (M + 1)) * (ε / 4) := by
        dsimp only [η]
        field_simp [hr1.ne', hM1.ne'] <;> ring
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ε / 4 := one_mul _
  have hrepl : ‖B - A‖ ≤ ε / 4 := calc
    ‖B - A‖ = ‖∑ j, (b j - a j) • v j‖ := by
      simp only [B, A, sub_smul, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ‖(b j - a j) • v j‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ _j : Fin m, η * M := Finset.sum_le_sum fun j _ => hsubstitution j
    _ = r * (η * M) := by simp [r, nsmul_eq_mul]
    _ ≤ ε / 4 := hbudget
  change ‖B - w‖ < ε
  calc
    ‖B - w‖ = ‖(B - A) + (A - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖B - A‖ + ‖A - w‖ := norm_add_le _ _
    _ ≤ ε / 4 + ε / 2 := add_le_add hrepl hpartition
    _ < ε := by linarith

#print axioms exists_torusPolynomial_sampling

end CriticalEmbedding.NewBatch05
