import CriticalEmbedding.NewBatch01.GramFamily.Smooth
import CriticalEmbedding.NewBatch01.HostRefinements.QuadraticPersistence

/-! One persistent menu of angular derivatives on the actual varying Gram unit shell. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D Z V S W E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At the reference material mark the raw affine readings give nonzero germs.
On one open material neighborhood the same finite unit-ray menu detects all
normalized original quadratics read on the varying Gram unit shell. -/
theorem exists_persistent_gram_unit_mixedStress_ray_menu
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
    ∃ (U : Set D) (s : Finset (ℕ × {v : Z // ‖v‖ = 1})) (N : ℕ) (c : ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ×ˢ K ⊆ O ∧ 0 < c ∧ (∀ k ∈ s, k.1 ≤ N) ∧
      ∀ p ∈ U, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
        homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 → ∀ x ∈ K,
          ∃ k ∈ s, k.1 ≤ N ∧
            c < |iteratedDeriv k.1 (fun t : ℝ => Q (ν (p, x + t • (k.2 : Z)))) 0| := by
  let ξ := fun w : D × Z => e (1, σ w)
  let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
  let L := e.symm.trans (homogeneousCoordinateEquiv E)
  let τ := fun w : D × Z => L (ν w)
  have hν : ContDiffOn ℝ ∞ ν O :=
    (mixedStress_gram_family_contDiffOn j C e G σ hσ hcoeff hG).1
  have hs : ContDiffOn ℝ ∞ τ O := L.contDiff.comp_contDiffOn hν
  have ha' (x : Z) (hx : x ∈ K) : AnalyticAt ℝ (fun y => τ (p₀,y)) x := by
    have hg₀ : (G p₀).PosDef := hG (p₀,x) (hguard ⟨rfl,hx⟩)
    have hpos : 0 < G p₀ (ξ (p₀,x)) :=
      (mixedStress_gram_unit_readings j C e (G p₀) hg₀ (σ (p₀,x))).1
    have hξ : AnalyticAt ℝ (fun y => ξ (p₀,y)) x :=
      (e.analyticAt _).comp_of_eq (analyticAt_const.prod (ha x hx)) rfl
    have hq : AnalyticAt ℝ (fun y => G p₀ (ξ (p₀,y))) x :=
      (analyticAt_quadratic_of_finiteDimensional (G p₀) _).comp_of_eq hξ rfl
    have hsqrt : AnalyticAt ℝ (fun y => Real.sqrt (G p₀ (ξ (p₀,y)))) x :=
      (Real.contDiffAt_sqrt (n := ω) hpos.ne').analyticAt.comp_of_eq
        (f := fun y : Z => G p₀ (ξ (p₀,y))) hq rfl
    have hunit : AnalyticAt ℝ (fun y => ν (p₀,y)) x :=
      (hsqrt.inv (Real.sqrt_pos.mpr hpos).ne').smul hξ
    exact (L.analyticAt _).comp_of_eq hunit rfl
  have hne' (q : QuadraticForm ℝ (Fin (Module.finrank ℝ (ℝ × E)) → ℝ)) (hq : q ≠ 0)
      (x : Z) (hx : x ∈ K) : ¬ (fun y => q (τ (p₀,y))) =ᶠ[𝓝 x] 0 := by
    let Q := q.comp L.toLinearMap
    have hQ : Q ≠ 0 := by
      intro hz
      apply hq
      ext v
      simpa [Q] using congrArg (fun B : QuadraticForm ℝ (StrongDual ℝ V) => B (L.symm v)) hz
    have hg₀ : (G p₀).PosDef := hG (p₀,x) (hguard ⟨rfl,hx⟩)
    intro hzero
    apply hne Q hQ x hx
    filter_upwards [hzero] with y hy
    have hread := mixedStress_gram_unit_readings j C e (G p₀) hg₀ (σ (p₀,y))
    have hmul : (G p₀ (ξ (p₀,y)))⁻¹ * Q (ξ (p₀,y)) = 0 :=
      (hread.2.2.2 Q).symm.trans hy
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hread.1.ne')
  obtain ⟨U,s,N,c,hU,hp₀,hUK,hc,hN,hfloor⟩ :=
    exists_persistent_quadratic_ray_menu τ p₀ hK hO hguard hs ha' hne'
  refine ⟨U,s,N,c,hU,hp₀,hUK,hc,hN,?_⟩
  intro p hp Q hu x hx
  let q := Q.comp L.symm.toLinearMap
  have hq : ‖quadraticCoefficientFunctional q‖ = 1 := hu
  obtain ⟨k,hk,hkc⟩ := hfloor p hp q hq x hx
  refine ⟨k,hk,hN k hk,?_⟩
  have hread (y : Z) : q (τ (p,y)) = Q (ν (p,y)) :=
    congrArg Q (L.symm_apply_apply (ν (p,y)))
  simpa only [hread] using hkc

end CriticalEmbedding.NewBatch01
