import CriticalEmbedding.NewBatch01.GramFamily.Persistence
import CriticalEmbedding.NewBatch07.Sublevel.LocalizedFamily
import CriticalEmbedding.NewBatch07.Sublevel.ParametricBoxes
import CriticalEmbedding.NewBatch07.Sublevel.ParametricCover

/-!
# Uniform sublevel estimates for the varying Gram-unit mixed-stress family
-/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.NewBatch07.Sublevel
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D Z V S W E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Nontrivial Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One material neighborhood supports a common sublevel estimate for every
Gram-unit reading on each compact material guard and the original angular set. -/
theorem exists_persistent_gram_unit_mixedStress_sublevel_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → E)
    (p₀ : D) {K : Set Z} {O : Set (D × Z)}
    (hK : IsCompact K) (hO : IsOpen O) (hguard : {p₀} ×ˢ K ⊆ O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun w : D × Z =>
      quadraticCoefficientFunctional ((G w.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O)
    (hG : ∀ w ∈ O, (G w.1).PosDef)
    (ha : ∀ x ∈ K, AnalyticAt ℝ (fun y => σ (p₀, y)) x)
    (hne : ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (e (1,σ (p₀,y)))) =ᶠ[𝓝 x] 0) :
    let ξ := fun w : D × Z => e (1, σ w)
    let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
    ∃ U : Set D, IsOpen U ∧ p₀ ∈ U ∧ U ×ˢ K ⊆ O ∧
      ∀ T : Set D, IsCompact T → T ⊆ U →
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
          ∃ (B ε : ℝ) (A : ℕ), 0 < B ∧ 0 < ε ∧ 0 < A ∧
            ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
              homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {x ∈ K | |Q (ν (p, x))| ≤ t} ≤ ENNReal.ofReal (B * t ^ ((A : ℝ)⁻¹)) := by
  let ξ := fun w : D × Z => e (1, σ w)
  let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
  let L := e.symm.trans (homogeneousCoordinateEquiv E)
  let m := Module.finrank ℝ (ℝ × E)
  let Coeff := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let feature (w : D × Z) (ij : Fin m × Fin m) := L (ν w) ij.1 * L (ν w) ij.2
  let f (w : (D × Coeff) × Z) := w.1.2 (feature (w.1.1, w.2))
  let O' : Set ((D × Coeff) × Z) := (fun w => (w.1.1, w.2)) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (by fun_prop)
  have hν : ContDiffOn ℝ ∞ ν O := (mixedStress_gram_family_contDiffOn j C e G σ hσ hcoeff hG).1
  have hτ : ContDiffOn ℝ ∞ (fun w => L (ν w)) O := L.contDiff.comp_contDiffOn hν
  have hf : ContDiffOn ℝ ∞ f O' := by
    intro w hw
    have hproj : ContDiffAt ℝ ∞ (fun z : (D × Coeff) × Z => (z.1.1, z.2)) w := by fun_prop
    have hs : ContDiffAt ℝ ∞ (fun z : (D × Coeff) × Z => L (ν (z.1.1, z.2))) w :=
      (hτ.contDiffAt (hO.mem_nhds hw)).comp (g := fun y : D × Z => L (ν y)) w hproj
    have hfeat : ContDiffAt ℝ ∞ (fun z : (D × Coeff) × Z => feature (z.1.1, z.2)) w := by
      apply contDiffAt_pi.mpr
      intro ij
      exact (((ContinuousLinearMap.proj (R := ℝ) ij.1).contDiff).contDiffAt.comp w hs).mul
        (((ContinuousLinearMap.proj (R := ℝ) ij.2).contDiff).contDiffAt.comp w hs)
    have hb : ContDiffAt ℝ ∞ (fun z : (D × Coeff) × Z => z.1.2) w := by fun_prop
    exact (hb.clm_apply hfeat).contDiffWithinAt
  obtain ⟨g, heq, hmeas, hgerm⟩ := exists_localized_measurable_family hO' hf.continuousOn
  have hg : ContDiffOn ℝ ∞ g O' := hf.congr heq
  obtain ⟨U, s, N, c, hU, h₀, hUK, hc, _, hmenu⟩ :=
    exists_persistent_gram_unit_mixedStress_ray_menu j C e G σ p₀ hK hO hguard hσ hcoeff hG ha hne
  refine ⟨U, hU, h₀, hUK, ?_⟩
  intro T hT hTU μ hμ
  let : IsAddHaarMeasure μ := hμ
  let P₀ : Set (D × Coeff) := T ×ˢ quadraticCoefficientSphere m
  have hP₀ : IsCompact P₀ := hT.prod (isCompact_quadraticCoefficientSphere m)
  have hresult : ∃ (B ε : ℝ) (A : ℕ), 0 < B ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |g (p, x)| ≤ t} ≤ ENNReal.ofReal (B * t ^ ((A : ℝ)⁻¹)) := by
    apply exists_uniform_sublevel_of_local_witnesses μ P₀ K hP₀ hK (fun p x => g (p, x))
    rintro ⟨p, b⟩ ⟨hp, hb, q, rfl⟩ x hx
    let Q := q.comp L.toLinearMap
    have hQ : homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 := by
      change ‖quadraticCoefficientFunctional (Q.comp L.symm.toLinearMap)‖ = 1
      have hq : Q.comp L.symm.toLinearMap = q := by
        ext v
        exact congrArg q (L.apply_symm_apply v)
      rw [hq]
      change ‖quadraticCoefficientLinearMap m q‖ = 1
      simpa using hb
    obtain ⟨k, _, _, hkc⟩ := hmenu p (hTU hp) Q hQ x hx
    let b := quadraticCoefficientFunctional q
    let v : Z := k.2
    let ray (w : (D × Coeff) × Z) := iteratedDeriv k.1 (fun t : ℝ => g (w.1, w.2 + t • v)) 0
    have hox : ((p, b), x) ∈ O' := hUK ⟨hTU hp, hx⟩
    have hread (y : Z) : f ((p, b), y) = Q (ν (p, y)) :=
      quadraticCoefficientFunctional_apply_outer q (L (ν (p, y)))
    have hcline : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by simpa using hcline.tendsto
    have heval : ray ((p, b), x) = iteratedDeriv k.1 (fun t : ℝ => Q (ν (p, x + t • v))) 0 := by
      calc
        _ = iteratedDeriv k.1 (fun t : ℝ => f ((p, b), x + t • v)) 0 :=
          Filter.EventuallyEq.iteratedDeriv_eq k.1 ((hgerm (p, b) x hox).comp_tendsto hline)
        _ = _ := congrArg (fun ℓ : ℝ → ℝ => iteratedDeriv k.1 ℓ 0) (funext fun t => hread (x + t • v))
    have hlarge : c < |ray ((p, b), x)| := by rw [heval]; exact hkc
    have hj : ContinuousOn ray O' :=
      continuousOn_angular_iteratedDeriv_of_contDiffOn hO' (hg.of_le (by simp)) v
    have hfloor : ∀ᶠ w in 𝓝 ((p, b), x), c ≤ |ray w| :=
      ((hj.continuousAt (hO'.mem_nhds hox)).abs.eventually (lt_mem_nhds hlarge)).mono
        fun _ h => h.le
    by_cases hzero : k.1 = 0
    · have hval : {w : (D × Coeff) × Z | c ≤ |g w|} ∈ 𝓝 ((p, b), x) := by
        change ∀ᶠ w in 𝓝 ((p, b), x), c ≤ |g w|
        simpa [ray, hzero] using hfloor
      obtain ⟨V₀, hV₀, S₀, hS₀, hrect⟩ := mem_nhds_prod_iff.mp hval
      refine ⟨V₀, S₀, 0, c, 0, hV₀, hS₀, hc, le_rfl, ?_, fun h => (Nat.lt_irrefl _ h).elim⟩
      exact fun _ _ hq _ hy => hrect ⟨hq, hy⟩
    · have hv : v ≠ 0 := by
        intro hz
        have hvnorm : ‖v‖ = 1 := k.2.property
        simp [hz] at hvnorm
      have hsmooth : ∀ᶠ w : (D × Coeff) × Z in 𝓝 ((p, b), x),
          ContDiffAt ℝ k.1 (fun y => g (w.1, y)) w.2 := by
        filter_upwards [hO'.mem_nhds hox] with w hw
        have hslice : ContDiffAt ℝ ∞ (fun y : Z => (w.1, y)) w.2 := by fun_prop
        have hjet : ContDiffAt ℝ ∞ g (w.1, w.2) := hg.contDiffAt (hO'.mem_nhds hw)
        exact (hjet.comp w.2 hslice).of_le (by simp)
      obtain ⟨V₀, S₀, D₀, hV₀, hS₀, _, hD₀, he⟩ :=
        exists_parametric_local_sublevel_estimate_on μ P₀ (fun w _ => hmeas w)
          hv (Nat.pos_of_ne_zero hzero) hc hsmooth hfloor
      exact ⟨V₀, S₀, k.1, c, D₀, hV₀, hS₀, hc, hD₀, fun z => (hzero z).elim, fun _ => he⟩
  obtain ⟨B, ε, A, hB, hε, hA, hbound⟩ := hresult
  refine ⟨B, ε, A, hB, hε, hA, ?_⟩
  intro p hp Q hQ t ht htε
  let q := Q.comp L.symm.toLinearMap
  let b := quadraticCoefficientFunctional q
  have hbn : ‖b‖ = 1 := hQ
  have hb : b ∈ quadraticCoefficientSphere m := ⟨by simpa using hbn, ⟨q, rfl⟩⟩
  apply (measure_mono ?_).trans (hbound (p, b) ⟨hp, hb⟩ t ht htε)
  intro x hx
  have hox : ((p, b), x) ∈ O' := hUK ⟨hTU hp, hx.1⟩
  have hread : g ((p, b), x) = Q (ν (p, x)) := by
    calc
      g ((p, b), x) = f ((p, b), x) := heq hox
      _ = q (L (ν (p, x))) := quadraticCoefficientFunctional_apply_outer q _
      _ = _ := congrArg Q (L.symm_apply_apply (ν (p, x)))
  exact ⟨hx.1, hread.symm ▸ hx.2⟩

end CriticalEmbedding.NewBatch01
