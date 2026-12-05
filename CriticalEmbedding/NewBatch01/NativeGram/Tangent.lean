import CriticalEmbedding.NewBatch01.GramCoefficients.FiniteReadings
import CriticalEmbedding.Foundations.Phase1.BundleMetricFlat
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The prescribed tangent cometric supplies the physical cotangent quadratic in its chart. -/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

/-- The true cotangent cometric in the chosen tangent chart is positive and
has smooth finite coefficients along every smooth material-point map. -/
theorem tangentChart_cometric_posDef_and_contDiffOn_coefficients
    {P V M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (i : M) (x : P → M) {O : Set P}
    (hx : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ x O)
    (hchart : MapsTo x O
      (trivializationAt V (TangentSpace 𝓘(ℝ, V) : M → Type _) i).baseSet)
    {m : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] StrongDual ℝ V) :
    let F := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let A := fun p : P => ContinuousLinearMap.inCoordinates V F
      (StrongDual ℝ V) (fun y => StrongDual ℝ (F y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : P =>
      LinearMap.BilinMap.toQuadraticMap (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    (∀ p ∈ O, (G p).PosDef ∧ ∀ ξ : StrongDual ℝ V, G p ξ = ξ ((A p).inverse ξ)) ∧
      ContDiffOn ℝ ∞ (fun p => quadraticCoefficientFunctional ((G p).comp T)) O := by
  let F := (TangentSpace 𝓘(ℝ, V) : M → Type _)
  let A (p : P) := ContinuousLinearMap.inCoordinates V F
    (StrongDual ℝ V) (fun y => StrongDual ℝ (F y))
    i (x p) i (x p) (g.inner (x p))
  let G (p : P) : QuadraticForm ℝ (StrongDual ℝ V) :=
    LinearMap.BilinMap.toQuadraticMap (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
  let s (p : P) := TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
    (E := fun y : M => F y →L[ℝ] F y →L[ℝ] ℝ) (x p) (g.inner (x p))
  let t := trivializationAt (V →L[ℝ] V →L[ℝ] ℝ)
    (fun y : M => F y →L[ℝ] F y →L[ℝ] ℝ) i
  have hs : ContMDiffOn 𝓘(ℝ, P) ((𝓘(ℝ, V)).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞ s O :=
    g.contMDiff.comp_contMDiffOn hx
  have hdomain : MapsTo s O t.source := fun p hp =>
    t.mem_source.mpr ⟨hchart hp, hchart hp, Set.mem_univ (x p)⟩
  have hA : ContDiffOn ℝ ∞ A O := by
    let : RiemannianBundle F := ⟨g.toRiemannianMetric⟩
    have hcoordinates := (Bundle.Trivialization.contMDiffOn_iff (e := t) (f := s)
      (IB := 𝓘(ℝ,V)) (IM := 𝓘(ℝ,P)) hdomain).mp hs
    exact hcoordinates.2.contDiffOn
  let e (p : P) (hp : p ∈ O) :=
    (trivializationAt V F i).continuousLinearEquivAt ℝ (x p) (hchart hp)
  have heval (p : P) (hp : p ∈ O) (v w : V) :
      A p v w = g.inner (x p) ((e p hp).symm v) ((e p hp).symm w) := by
    simpa [A, e] using (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
      (ϕ := g.inner (x p)) (v := v) (w := w) (hchart hp) (hchart hp) (Set.mem_univ (x p)))
  have hpos (p : P) (hp : p ∈ O) (v : V) (hv : v ≠ 0) : 0 < A p v v := by
    rw [heval p hp]
    exact g.pos (x p) _ ((e p hp).symm.map_ne_zero_iff.mpr hv)
  have hinv (p : P) (hp : p ∈ O) : (A p).IsInvertible := by
    have hinj : Function.Injective (A p) := (injective_iff_map_eq_zero (A p)).mpr fun v hv => by
      by_contra hn
      exact (hpos p hp v hn).ne' (congrArg (fun f : StrongDual ℝ V => f v) hv)
    have he : Module.finrank ℝ V = Module.finrank ℝ (StrongDual ℝ V) :=
      Subspace.dual_finrank_eq.symm.trans
        (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).finrank_eq
    exact ⟨((A p).toLinearMap.linearEquivOfInjective hinj he).toContinuousLinearEquiv, rfl⟩
  have hread (p : P) (ξ : StrongDual ℝ V) : G p ξ = ξ ((A p).inverse ξ) := rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    refine ⟨?_, hread p⟩
    intro ξ hξ
    obtain ⟨L, hL⟩ := hinv p hp
    have hv := hpos p hp (L.symm ξ) (L.symm.map_ne_zero_iff.mpr hξ)
    rw [hread, ← hL, ContinuousLinearMap.inverse_equiv]
    simpa only [← hL, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using hv
  · have hi : ContDiffOn ℝ ∞ (fun p => (A p).inverse) O := fun p hp =>
      (hinv p hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (hA p hp)
    have hsmooth (ξ : StrongDual ℝ V) : ContDiffOn ℝ ∞ (fun p => G p ξ) O :=
      ξ.contDiff.comp_contDiffOn (hi.clm_apply (contDiffOn_const (c := ξ)))
    exact (contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings G T).mpr
      ⟨fun i => hsmooth _, fun i j _ => hsmooth _⟩

end CriticalEmbedding.NewBatch01
