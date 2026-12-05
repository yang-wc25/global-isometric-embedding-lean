import CriticalEmbedding.NewBatch01.HostJetFloor
import CriticalEmbedding.NewBatch07.Sublevel.UniformAnalyticSublevel

/-!
# Sublevel bounds for the original quadratic family on one analytic host

The coefficient parameter runs through the genuine compact sphere of symmetric
quadratic coefficients. The measure is additive Haar measure on the coordinate
model. No measure on the physical rank stratum is identified here.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter MeasureTheory Measure
open scoped Topology ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Uniform coordinate sublevel decay for all genuine quadratics of coefficient
norm one on the same compact analytic host guard. -/
theorem all_unit_quadratics_sublevel_bound {m : ℕ}
    (μ : Measure Z) [IsAddHaarMeasure μ] (σ : Z → Fin m → ℝ)
    {K : Set Z} (hK : IsCompact K) (hσ : ∀ x ∈ K, AnalyticAt ℝ σ x)
    (hne : ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (σ y)) =ᶠ[𝓝 x] 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), ‖quadraticCoefficientFunctional Q‖ = 1 →
        ∀ t : ℝ, 0 < t → t < ε →
          μ {x ∈ K | |Q (σ x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  let P := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let feature (y : Z) (ij : Fin m × Fin m) := σ y ij.1 * σ y ij.2
  let f (z : P × Z) := z.1 (feature z.2)
  let U : Set (P × Z) := Prod.snd ⁻¹' {y | AnalyticAt ℝ σ y}
  have hopen : IsOpen U := (isOpen_analyticAt ℝ σ).preimage continuous_snd
  have hcover : quadraticCoefficientSphere m ×ˢ K ⊆ U := fun z hz => hσ z.2 hz.2
  have ha {y : Z} (hy : AnalyticAt ℝ σ y) : AnalyticAt ℝ feature y := by
    apply AnalyticAt.pi
    intro ij
    exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).analyticAt _ |>.comp hy).mul
      ((ContinuousLinearMap.proj (R := ℝ) ij.2).analyticAt _ |>.comp hy)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro z hz
    have hfeature : ContDiffAt ℝ ∞ (fun w : P × Z => feature w.2) z :=
      (ha hz).contDiffAt.comp z contDiffAt_snd
    exact (contDiffAt_fst.clm_apply hfeature).contDiffWithinAt
  have hqa : ∀ p ∈ quadraticCoefficientSphere m, ∀ x ∈ K,
      AnalyticAt ℝ (fun y => f (p, y)) x := by
    intro p _ x hx
    exact (p.analyticAt _).comp (ha (hσ x hx))
  have hqn : ∀ p ∈ quadraticCoefficientSphere m, ∀ x ∈ K,
      ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0 := by
    rintro b ⟨hb, Q, rfl⟩ x hx
    have hnorm : ‖quadraticCoefficientLinearMap m Q‖ = 1 := by simpa using hb
    have hQ : Q ≠ 0 := by rintro rfl; simp at hnorm
    change ¬ ∀ᶠ y in 𝓝 x,
      quadraticCoefficientFunctional Q (fun ij => σ y ij.1 * σ y ij.2) = 0
    intro hz
    apply hne Q hQ x hx
    filter_upwards [hz] with y hy
    exact (quadraticCoefficientFunctional_apply_outer Q (σ y)).symm.trans hy
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_uniform_analytic_sublevel_bound_of_open_host
      μ (isCompact_quadraticCoefficientSphere m) hK hopen hcover hf hqa hqn
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro Q hQ t ht hsmall
  have hmem : quadraticCoefficientFunctional Q ∈ quadraticCoefficientSphere m :=
    ⟨by simpa using hQ, ⟨Q, rfl⟩⟩
  have hval (y : Z) : f (quadraticCoefficientFunctional Q, y) = Q (σ y) :=
    quadraticCoefficientFunctional_apply_outer Q (σ y)
  simpa only [hval] using hbound (quadraticCoefficientFunctional Q) hmem t ht hsmall

/-- The affine host estimate retains the original homogeneous quadratic and
the specified coordinate coefficient norm, including constant and linear terms. -/
theorem all_unit_affine_host_sublevel_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Z) [IsAddHaarMeasure μ] (σ : Z → E)
    {K : Set Z} (hK : IsCompact K) (hσ : ∀ x ∈ K, AnalyticAt ℝ σ x)
    (hne : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (1, σ y)) =ᶠ[𝓝 x] 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ t : ℝ, 0 < t → t < ε →
          μ {x ∈ K | |Q (1, σ x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  let e := homogeneousCoordinateEquiv E
  let σ' (y : Z) := e (1, σ y)
  have ha (x) (hx : x ∈ K) : AnalyticAt ℝ σ' x :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod (hσ x hx))
  have hne' (q : QuadraticForm ℝ (Fin (Module.finrank ℝ (ℝ × E)) → ℝ)) (hq : q ≠ 0)
      (x : Z) (hx : x ∈ K) : ¬ (fun y => q (σ' y)) =ᶠ[𝓝 x] 0 := by
    apply hne (q.comp e.toLinearEquiv.toLinearMap) _ x hx
    intro h
    apply hq
    ext v
    simpa using congrArg (fun g : QuadraticForm ℝ (ℝ × E) => g (e.symm v)) h
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ :=
    all_unit_quadratics_sublevel_bound μ σ' hK ha hne'
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro Q hQ t ht hsmall
  simpa [σ'] using hbound (Q.comp e.symm.toLinearEquiv.toLinearMap) hQ t ht hsmall

end CriticalEmbedding.NewBatch01
