import CriticalEmbedding.NewBatch01.HostJetFloor
import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
import CriticalEmbedding.NewBatch07.Sublevel.ParametricWitness

/-! Unit angular rays for the original quadratics on an ordinary host. -/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter CriticalEmbedding.Coefficients.Continuation
open scoped Topology ContDiff

/-- The true pivot parameter space has unit directions, even with no free coordinates. -/
theorem ordinary_pivot_model_nontrivial {r d : ℕ} (hr : 4 ≤ r) :
    Nontrivial (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) := by
  let : NeZero (r - 2) := ⟨by omega⟩
  infer_instance

/-- A single finite menu of unit lines detects every normalized original quadratic
on the compact angular guard. Each derivative holds the quadratic fixed. -/
theorem all_unit_affine_host_ray_menu
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z]
    (σ : Z → E) {K : Set Z} (hK : IsCompact K)
    (hσ : ∀ x ∈ K, AnalyticAt ℝ σ x)
    (hne : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (1, σ y)) =ᶠ[𝓝 x] 0) :
    ∃ (s : Finset (ℕ × {v : Z // ‖v‖ = 1})) (N : ℕ) (c : ℝ), 0 < c ∧
      (∀ j ∈ s, j.1 ≤ N) ∧
      ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ x ∈ K, ∃ j ∈ s,
          c < |iteratedDeriv j.1 (fun t : ℝ => Q (1, σ (x + t • (j.2 : Z)))) 0| := by
  let m := Module.finrank ℝ (ℝ × E)
  let χ := homogeneousCoordinateEquiv E
  let v (y : Z) : Fin m → ℝ := χ (1, σ y)
  let feature (y : Z) (ij : Fin m × Fin m) := v y ij.1 * v y ij.2
  let P := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let f (z : P × Z) := z.1 (feature z.2)
  let U : Set (P × Z) := Prod.snd ⁻¹' {y | AnalyticAt ℝ σ y}
  let G : Set (P × Z) := (quadraticCoefficientSphere m) ×ˢ K
  have hopen : IsOpen U := (isOpen_analyticAt ℝ σ).preimage continuous_snd
  have hcompact : IsCompact G := (isCompact_quadraticCoefficientSphere m).prod hK
  have hGU : G ⊆ U := fun z hz => hσ z.2 hz.2
  have ha {y : Z} (hy : AnalyticAt ℝ σ y) : AnalyticAt ℝ feature y := by
    have hv : AnalyticAt ℝ v y :=
      (χ.analyticAt _).comp (analyticAt_const.prod hy)
    apply AnalyticAt.pi
    intro ij
    exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).analyticAt _ |>.comp hv).mul
      ((ContinuousLinearMap.proj (R := ℝ) ij.2).analyticAt _ |>.comp hv)
  have hdiff : ContDiffOn ℝ ∞ f U := by
    intro z hz
    have hfeature : ContDiffAt ℝ ∞ (fun w : P × Z => feature w.2) z :=
      ((ha hz).contDiffAt).comp z contDiffAt_snd
    exact (contDiffAt_fst.clm_apply hfeature).contDiffWithinAt
  have hqa (z : P × Z) (hz : z ∈ G) : AnalyticAt ℝ (fun y => f (z.1, y)) z.2 :=
    (z.1.analyticAt _).comp (ha (hGU hz))
  have hqn : ∀ z ∈ G, ¬ ∀ᶠ y in 𝓝 z.2, f (z.1, y) = 0 := by
    rintro ⟨b, x⟩ ⟨⟨hb, Q, rfl⟩, hx⟩
    have hnorm : ‖quadraticCoefficientLinearMap m Q‖ = 1 := by simpa using hb
    have hQ : Q ≠ 0 := by rintro rfl; simp at hnorm
    have hQ' : Q.comp χ.toLinearEquiv.toLinearMap ≠ 0 := by
      intro h
      apply hQ
      ext w
      simpa using congrArg (fun g : QuadraticForm ℝ (ℝ × E) => g (χ.symm w)) h
    change ¬ ∀ᶠ y in 𝓝 x,
      quadraticCoefficientFunctional Q (fun ij => v y ij.1 * v y ij.2) = 0
    intro hzero
    apply hne (Q.comp χ.toLinearEquiv.toLinearMap) hQ' x hx
    filter_upwards [hzero] with y hy
    change Q (v y) = 0
    simpa only [quadraticCoefficientFunctional_apply_outer] using hy
  obtain ⟨s, N, c, hc, hN, _, hcover⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_finite_unit_angular_menu_of_smooth_family
      hopen hdiff hcompact hGU hqa hqn
  refine ⟨s, N, c, hc, hN, ?_⟩
  intro Q hQ x hx
  let q := Q.comp χ.symm.toLinearEquiv.toLinearMap
  change ‖quadraticCoefficientFunctional q‖ = 1 at hQ
  have hz : (quadraticCoefficientFunctional q, x) ∈ G :=
    ⟨⟨by simpa using hQ, ⟨q, rfl⟩⟩, hx⟩
  obtain ⟨j, hj, _, hjc⟩ := mem_iUnion₂.mp (hcover hz)
  refine ⟨j, hj, ?_⟩
  have hident (y : Z) : f (quadraticCoefficientFunctional q, y) = Q (1, σ y) := by
    change quadraticCoefficientFunctional q (fun ij => v y ij.1 * v y ij.2) = _
    rw [quadraticCoefficientFunctional_apply_outer]
    exact congrArg Q (χ.symm_apply_apply (1, σ y))
  change c < |iteratedDeriv j.1 (fun t : ℝ =>
    f (quadraticCoefficientFunctional q, x + t • (j.2 : Z))) 0| at hjc
  simpa only [hident] using hjc

end CriticalEmbedding.NewBatch01
