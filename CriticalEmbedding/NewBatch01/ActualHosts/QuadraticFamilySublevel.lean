import CriticalEmbedding.NewBatch01.ActualHosts.QuadraticSublevel

/-!
# Uniform original-quadratic bounds in a supplied smooth host family

The material parameter and the angular variable use one fixed local model.
Only angular slices are analytic. Joint smoothness supplies the continuous
angular jets required by the published general sublevel producer.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter MeasureTheory Measure
open scoped Topology ContDiff

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The constants are chosen before the material mark and the normalized
quadratic. Every angular slice retains its original coefficient functional. -/
theorem all_unit_quadratics_family_sublevel_bound {m : ℕ}
    (μ : Measure Z) [IsAddHaarMeasure μ] (σ : P × Z → Fin m → ℝ)
    {P₀ : Set P} {K : Set Z} {O : Set (P × Z)}
    (hP : IsCompact P₀) (hK : IsCompact K) (hO : IsOpen O) (hcover : P₀ ×ˢ K ⊆ O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (haσ : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => σ (p, y)) x)
    (hne : ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), Q ≠ 0 →
      ∀ p ∈ P₀, ∀ x ∈ K, ¬ (fun y => Q (σ (p, y))) =ᶠ[𝓝 x] 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)),
        ‖quadraticCoefficientFunctional Q‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
          μ {x ∈ K | |Q (σ (p, x))| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  let Coeff := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let feature (w : P × Z) (ij : Fin m × Fin m) := σ w ij.1 * σ w ij.2
  let f (w : (Coeff × P) × Z) := w.1.1 (feature (w.1.2, w.2))
  let U : Set ((Coeff × P) × Z) := (fun w => (w.1.2, w.2)) ⁻¹' O
  have hopen : IsOpen U := hO.preimage (by fun_prop)
  have hGU : (quadraticCoefficientSphere m ×ˢ P₀) ×ˢ K ⊆ U :=
    fun w hw => hcover ⟨hw.1.2, hw.2⟩
  have hfeature {p : P} {x : Z} (h : AnalyticAt ℝ (fun y => σ (p, y)) x) :
      AnalyticAt ℝ (fun y => feature (p, y)) x := by
    apply AnalyticAt.pi
    intro ij
    exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).analyticAt _ |>.comp h).mul
      ((ContinuousLinearMap.proj (R := ℝ) ij.2).analyticAt _ |>.comp h)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro w hw
    have hs : ContDiffAt ℝ ∞ (fun v : (Coeff × P) × Z => σ (v.1.2, v.2)) w :=
      (hσ.contDiffAt (hO.mem_nhds hw)).comp w (by fun_prop)
    have ht : ContDiffAt ℝ ∞ (fun v : (Coeff × P) × Z => feature (v.1.2, v.2)) w := by
      apply contDiffAt_pi.mpr
      intro ij
      exact (((ContinuousLinearMap.proj (R := ℝ) ij.1).contDiff).contDiffAt.comp w hs).mul
        (((ContinuousLinearMap.proj (R := ℝ) ij.2).contDiff).contDiffAt.comp w hs)
    have hb : ContDiffAt ℝ ∞ (fun v : (Coeff × P) × Z => v.1.1) w := by fun_prop
    exact (hb.clm_apply ht).contDiffWithinAt
  have hqa : ∀ b ∈ quadraticCoefficientSphere m ×ˢ P₀, ∀ x ∈ K,
      AnalyticAt ℝ (fun y => f (b, y)) x := by
    intro b hb x hx
    exact (b.1.analyticAt _).comp (hfeature (haσ b.2 hb.2 x hx))
  have hqn : ∀ b ∈ quadraticCoefficientSphere m ×ˢ P₀, ∀ x ∈ K,
      ¬ ∀ᶠ y in 𝓝 x, f (b, y) = 0 := by
    rintro ⟨b, p⟩ ⟨⟨hb, Q, rfl⟩, hp⟩ x hx
    have hnorm : ‖quadraticCoefficientLinearMap m Q‖ = 1 := by simpa using hb
    have hQ : Q ≠ 0 := by rintro rfl; simp at hnorm
    change ¬ ∀ᶠ y in 𝓝 x,
      quadraticCoefficientFunctional Q (fun ij => σ (p, y) ij.1 * σ (p, y) ij.2) = 0
    intro hz
    apply hne Q hQ p hp x hx
    filter_upwards [hz] with y hy
    exact (quadraticCoefficientFunctional_apply_outer Q (σ (p, y))).symm.trans hy
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_uniform_analytic_sublevel_bound_of_open_host
      μ ((isCompact_quadraticCoefficientSphere m).prod hP) hK hopen hGU hf hqa hqn
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro p hp Q hQ t ht hsmall
  have hmem : (quadraticCoefficientFunctional Q, p) ∈ quadraticCoefficientSphere m ×ˢ P₀ :=
    ⟨⟨by simpa using hQ, ⟨Q, rfl⟩⟩, hp⟩
  have hval (y : Z) : f ((quadraticCoefficientFunctional Q, p), y) = Q (σ (p, y)) :=
    quadraticCoefficientFunctional_apply_outer Q (σ (p, y))
  simpa only [hval] using hbound (quadraticCoefficientFunctional Q, p) hmem t ht hsmall

/-- One fixed homogeneous coordinate norm gives simultaneous bounds over the
whole compact material set, without requiring analyticity in that parameter. -/
theorem all_unit_affine_host_family_sublevel_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Z) [IsAddHaarMeasure μ] (σ : P × Z → E)
    {P₀ : Set P} {K : Set Z} {O : Set (P × Z)}
    (hP : IsCompact P₀) (hK : IsCompact K) (hO : IsOpen O) (hcover : P₀ ×ˢ K ⊆ O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (haσ : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => σ (p, y)) x)
    (hne : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 →
      ∀ p ∈ P₀, ∀ x ∈ K, ¬ (fun y => Q (1, σ (p, y))) =ᶠ[𝓝 x] 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ t : ℝ, 0 < t → t < ε →
          μ {x ∈ K | |Q (1, σ (p, x))| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  let e := homogeneousCoordinateEquiv E
  let σ' (w : P × Z) := e (1, σ w)
  have hs : ContDiffOn ℝ ∞ σ' O :=
    e.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hσ)
  have ha (p) (hp : p ∈ P₀) (x) (hx : x ∈ K) :
      AnalyticAt ℝ (fun y => σ' (p, y)) x :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod (haσ p hp x hx))
  have hne' (q : QuadraticForm ℝ (Fin (Module.finrank ℝ (ℝ × E)) → ℝ)) (hq : q ≠ 0)
      (p) (hp : p ∈ P₀) (x) (hx : x ∈ K) :
      ¬ (fun y => q (σ' (p, y))) =ᶠ[𝓝 x] 0 := by
    apply hne (q.comp e.toLinearEquiv.toLinearMap) _ p hp x hx
    intro h
    apply hq
    ext v
    simpa using congrArg (fun g : QuadraticForm ℝ (ℝ × E) => g (e.symm v)) h
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ :=
    all_unit_quadratics_family_sublevel_bound μ σ' hP hK hO hcover hs ha hne'
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro p hp Q hQ t ht hsmall
  simpa [σ'] using hbound p hp (Q.comp e.symm.toLinearEquiv.toLinearMap) hQ t ht hsmall

end CriticalEmbedding.NewBatch01
