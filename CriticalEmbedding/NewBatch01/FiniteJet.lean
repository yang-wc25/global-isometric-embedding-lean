import CriticalEmbedding.NewBatch07.Sublevel.AngularWitness
import CriticalEmbedding.NewBatch07.Sublevel.CompactWitnessCover
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Directional derivative floors for an analytic host

The Taylor expansion of a real analytic germ contains only diagonal readings
when evaluated along a ray. Compactness then selects finitely many directions
and derivative orders with a common strictly positive floor.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform jet detection for an actual linear family of functions on a chart.
A parameter is a continuous linear functional on the analytic feature map's
target. Joint continuity of its directional readings follows by evaluation. -/
theorem compact_linear_analytic_directional_floor {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : E → F) {K : Set ((F →L[ℝ] ℝ) × E)} (hK : IsCompact K)
    (hg : ∀ z ∈ K, AnalyticAt ℝ g z.2)
    (hne : ∀ z ∈ K, ¬ z.1 ∘ g =ᶠ[𝓝 z.2] 0) :
    ∃ (s : Finset (ℕ × E)) (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ z ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
        c < |iteratedFDeriv ℝ j.1 (z.1 ∘ g) z.2 (fun _ => j.2)| := by
  let J (n : ℕ) (v : E) (z : (F →L[ℝ] ℝ) × E) :=
    z.1 (iteratedFDeriv ℝ n g z.2 (fun _ => v))
  have heq (z) (hz : z ∈ K) (n : ℕ) (v : E) :
      iteratedFDeriv ℝ n (z.1 ∘ g) z.2 (fun _ => v) = J n v z := by
    rw [z.1.iteratedFDeriv_comp_left ((hg z hz).contDiffAt (n := n)) le_rfl]
    rfl
  let H : Set ((F →L[ℝ] ℝ) × E) := Prod.snd ⁻¹' {x | AnalyticAt ℝ g x}
  have hH : IsOpen H := (isOpen_analyticAt ℝ g).preimage continuous_snd
  have hc (n : ℕ) (v : E) (z) (hz : z ∈ H) : ContinuousAt (J n v) z := by
    have ha : AnalyticOnNhd ℝ g {z.2} := fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ hz
    have hD := (ha.iteratedFDeriv n z.2 (by simp)).continuousAt
    have hEval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (fun _ => v)).continuous
    exact continuousAt_fst.clm_apply (hEval.continuousAt.comp (hD.comp continuousAt_snd))
  have hjet (z) (hz : z ∈ K) : ∃ n v, J n v z ≠ 0 := by
    obtain ⟨n, v, hv⟩ := CriticalEmbedding.NewBatch07.Sublevel.exists_ne_zero_diagonal_iteratedFDeriv
      ((z.1.analyticAt _).comp (hg z hz)) (hne z hz)
    exact ⟨n, v, (heq z hz n v) ▸ hv⟩
  obtain ⟨s, c, hpos, _, hall⟩ := CriticalEmbedding.NewBatch07.Sublevel.exists_finite_open_witness_cover
    (ι := ℕ × E) hK (fun _ => H) (fun j => J j.1 j.2) (fun _ => hH)
    (fun j z hz => (hc j.1 j.2 z hz).continuousWithinAt) (by
      intro z hz
      obtain ⟨n, v, hnv⟩ := hjet z hz
      exact ⟨(n, v), hg z hz, hnv⟩)
  refine ⟨s, s.sup Prod.fst, c, hpos, ?_⟩
  intro z hz
  obtain ⟨j, hj, _, hcj⟩ := mem_iUnion₂.mp (hall hz)
  exact ⟨j, hj, Finset.le_sup (f := Prod.fst) hj, heq z hz j.1 j.2 ▸ hcj⟩

/-- Given analytic coordinates of an ordinary host, form their genuine quadratic
monomials. Each functional on these entries gives a homogeneous quadratic
reading of the same coordinate map. -/
theorem compact_host_quadratic_directional_floor {m : ℕ} (σ : E → Fin m → ℝ)
    {K : Set ((((Fin m × Fin m) → ℝ) →L[ℝ] ℝ) × E)} (hK : IsCompact K)
    (hσ : ∀ z ∈ K, AnalyticAt ℝ σ z.2)
    (hne : ∀ z ∈ K, ¬ (fun y => z.1 (fun ij => σ y ij.1 * σ y ij.2)) =ᶠ[𝓝 z.2] 0) :
    ∃ (s : Finset (ℕ × E)) (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ z ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
        c < |iteratedFDeriv ℝ j.1
          (fun y => z.1 (fun ij => σ y ij.1 * σ y ij.2)) z.2 (fun _ => j.2)| := by
  let g (y : E) (ij : Fin m × Fin m) := σ y ij.1 * σ y ij.2
  apply compact_linear_analytic_directional_floor g hK _ hne
  intro z hz
  apply AnalyticAt.pi
  intro ij
  exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).analyticAt _ |>.comp (hσ z hz)).mul
    ((ContinuousLinearMap.proj (R := ℝ) ij.2).analyticAt _ |>.comp (hσ z hz))

local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- The dual vector of an actual quadratic form, in the matrix-entry coordinates
of its associated symmetric form. -/
def quadraticCoefficientFunctional {m : ℕ} (Q : QuadraticForm ℝ (Fin m → ℝ)) :
    ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, Q.toMatrix' i j • ContinuousLinearMap.proj (R := ℝ) (i, j)

/-- The associated matrix reads the original quadratic on the diagonal outer
product, including on the hyperplane at infinity. -/
theorem quadraticCoefficientFunctional_apply_outer {m : ℕ} (Q : QuadraticForm ℝ (Fin m → ℝ))
    (v : Fin m → ℝ) : quadraticCoefficientFunctional Q (fun ij => v ij.1 * v ij.2) = Q v := by
  have hB : Matrix.toLinearMap₂' ℝ Q.toMatrix' = Q.associated :=
    (LinearMap.toMatrix₂' ℝ).symm_apply_apply _
  rw [← Q.associated_eq_self_apply ℝ, ← hB, Matrix.toLinearMap₂'_apply]
  simp [quadraticCoefficientFunctional, smul_eq_mul, mul_comm, mul_assoc]

/-- Distinct genuine quadratics have distinct coefficient functionals. -/
theorem quadraticCoefficientFunctional_injective (m : ℕ) :
    Function.Injective (quadraticCoefficientFunctional (m := m)) := by
  intro Q Q' h
  ext v
  rw [← quadraticCoefficientFunctional_apply_outer Q v,
    ← quadraticCoefficientFunctional_apply_outer Q' v, h]

/-- Entrywise continuity of the symmetric matrices gives continuity of the
coefficient functionals in the operator norm. -/
theorem continuous_quadraticCoefficientFunctional {m : ℕ} {P : Type*} [TopologicalSpace P]
    (Q : P → QuadraticForm ℝ (Fin m → ℝ))
    (hQ : ∀ i j, Continuous fun p => (Q p).toMatrix' i j) :
    Continuous fun p => quadraticCoefficientFunctional (Q p) := by
  unfold quadraticCoefficientFunctional
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hQ i j).smul continuous_const

/-- The finite-jet floor for a continuously parametrized family of genuine
homogeneous quadratics on one analytic host map. Continuity is expressed in
the entries of the symmetric form and is independent of the chart derivatives. -/
theorem compact_homogeneous_quadratic_jet_floor {m : ℕ} {P : Type*} [TopologicalSpace P]
    (Q : P → QuadraticForm ℝ (Fin m → ℝ)) (σ : E → Fin m → ℝ)
    {K : Set (P × E)} (hK : IsCompact K)
    (hQ : ∀ i j, Continuous fun p => (Q p).toMatrix' i j)
    (hσ : ∀ z ∈ K, AnalyticAt ℝ σ z.2)
    (hne : ∀ z ∈ K, ¬ (fun x => Q z.1 (σ x)) =ᶠ[𝓝 z.2] 0) :
    ∃ (s : Finset (ℕ × E)) (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ z ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
        c < |iteratedFDeriv ℝ j.1 (fun x => Q z.1 (σ x)) z.2 (fun _ => j.2)| := by
  let f (z : P × E) := (quadraticCoefficientFunctional (Q z.1), z.2)
  have hf : Continuous f := ((continuous_quadraticCoefficientFunctional Q hQ).comp continuous_fst).prodMk continuous_snd
  have ha : ∀ z ∈ f '' K, AnalyticAt ℝ σ z.2 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hσ z hz
  have hnot : ∀ z ∈ f '' K,
      ¬ (fun y => z.1 (fun ij => σ y ij.1 * σ y ij.2)) =ᶠ[𝓝 z.2] 0 := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [f, quadraticCoefficientFunctional_apply_outer] using hne z hz
  obtain ⟨s, N, c, hc, h⟩ := compact_host_quadratic_directional_floor σ (hK.image hf) ha hnot
  refine ⟨s, N, c, hc, ?_⟩
  intro z hz
  simpa only [f, quadraticCoefficientFunctional_apply_outer] using h (f z) ⟨z, hz, rfl⟩

end CriticalEmbedding.NewBatch01
