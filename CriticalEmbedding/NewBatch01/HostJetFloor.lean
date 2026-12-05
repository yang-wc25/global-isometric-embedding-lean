import CriticalEmbedding.NewBatch01.QuadraticUnitSphere
import CriticalEmbedding.NewBatch01.OrdinaryHost

/-!
# Directional detection in coordinates on one ordinary host

The homogeneous ambient space is the product of the affine slice coordinate
and the original finite-dimensional space. One fixed basis identifies this
space with a coordinate space for normalizing all quadratic forms.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Fix homogeneous coordinates on the projective affine chart. -/
def homogeneousCoordinateEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (ℝ × E) ≃L[ℝ] (Fin (Module.finrank ℝ (ℝ × E)) → ℝ) :=
  (Module.finBasis ℝ (ℝ × E)).equivFun.toContinuousLinearEquiv

/-- The norm used to normalize ambient quadratics, measured in the fixed
homogeneous coordinates. -/
def homogeneousCoefficientNorm (Q : QuadraticForm ℝ (ℝ × E)) : ℝ :=
  ‖quadraticCoefficientFunctional (Q.comp (homogeneousCoordinateEquiv E).symm.toLinearEquiv.toLinearMap)‖

/-- The finite directional floor concerns the original homogeneous quadratic
evaluated along the original host, including its constant and linear affine terms. -/
theorem all_unit_affine_host_jet_floor (σ : Z → E) {K : Set Z}
    (hK : IsCompact K) (hσ : ∀ x ∈ K, AnalyticAt ℝ σ x)
    (hne : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (1, σ y)) =ᶠ[𝓝 x] 0) :
    ∃ (s : Finset (ℕ × Z)) (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ x ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
          c < |iteratedFDeriv ℝ j.1 (fun y => Q (1, σ y)) x (fun _ => j.2)| := by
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
  obtain ⟨s, N, c, hc, h⟩ := all_unit_quadratics_directional_jet_floor σ' hK ha hne'
  refine ⟨s, N, c, hc, ?_⟩
  intro Q hQ x hx
  simpa [σ'] using h (Q.comp e.symm.toLinearEquiv.toLinearMap) hQ x hx

open scoped Matrix.Norms.Frobenius

/-- A single submersive Schur high node supplies a neighborhood before the
ordinary host chart and its compact guard are chosen. On each such analytic
chart, every unit ambient quadratic uses the same finite menu and positive floor. -/
theorem exists_ordinary_host_jet_floor_neighborhood {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ (e : OpenPartialHomeomorph Z {x : E // (S x).rank = r - 2}) (K : Set Z),
        IsCompact K → K ⊆ e.source → (∀ x ∈ K, (e x : E) ∈ U) →
        (∀ x ∈ K, AnalyticAt ℝ (fun z => (e z : E)) x) →
        ∃ (s : Finset (ℕ × Z)) (N : ℕ) (c : ℝ), 0 < c ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
            ∀ x ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun y => Q (1, (e y : E))) x (fun _ => j.2)| := by
  obtain ⟨U, hU, hU0, hne⟩ :=
    exists_ordinary_host_germ_neighborhood_of_analytic_submersion (Z := Z) hr S T h0 ha hd ht
  refine ⟨U, hU, hU0, ?_⟩
  intro e K hK hsource hguard he
  exact all_unit_affine_host_jet_floor (fun z => (e z : E)) hK he
    (fun Q hQ x hx => hne e x (hsource hx) (hguard x hx) Q hQ)

end CriticalEmbedding.NewBatch01
