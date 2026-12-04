import CriticalEmbedding.Installation.InitialShapeScale
import CriticalEmbedding.Installation.UniformInitialNativeBalls
import CriticalEmbedding.Installation.InitialPositionScale
/-!
# The same prescribed-metric initial graph at all coupled stage scales

Fixed paper TeX 2026–2032 and 2277–2293. One H2 approximation is
chosen before every finite derivative grade. The actual normal Hessian
uses stage slope Aτ; the full initial metric error retains the fixed
accuracy divisor μ² chosen before H2. The finite physical chart family,
first-jet constants and original height margins are shared throughout.

This theorem retains the horizontal realization and H2 producer inputs.
It is an installation leaf, not the unconditional main embedding theorem.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A single global initial embedding supplies the original height margins,
all native first-jet bounds, and the coupled shape estimates on every
smaller whole unit ball, with no positive lower bound on the scale ratio. -/
theorem exists_initialGraph_all_orders_coupled_shape (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ b : M → E (2*n+1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b ∧ IsEmbedding b ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v ∧
        g'.inner x v v ≤ g.inner x v v) ∧
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
    ∃ chartFor : M → t, ∃ r > (0 : ℝ),
      (∀ x : M, let i := chartFor x
        x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
          ∀ y : E n, ‖y‖ ≤ 1 →
            chartAt (E n) (i : M) x + (s : ℝ) • y ∈ interior (K i)) ∧
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f → ∀ L : ℝ, 0 ≤ L →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
        0 < A → A < A₀ → L * A^2 ≤ 1/4 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ L * A^2 * g'.inner x v v) →
        ∀ μ ε : ℝ, 0 < μ → 0 < ε →
        ∃ η > (0 : ℝ), η ≤ 1/4 ∧ ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
          Reference.Draft.heightMargins F d cb db ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w) ∧
          (∀ x v, v ≠ 0 →
            let err := originalResidual g F x v v - H A x v v
            0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) ∧
          ∀ J : ℕ, ∃ s₀ > (0 : ℝ), s₀ ≤ r ∧ ∀ x : M,
            let e := chartAt (E n) ((chartFor x : t) : M)
            ∀ R : ℝ, ∀ hR : 0 < R, R ≤ s₀ → ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 →
              let s : {v : ℝ // 0 < v} := ⟨R*τ, mul_pos hR hτ⟩
              ∀ y : E n, ‖y‖ ≤ 1 →
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (nativeSecondFormArray
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s)) y‖ / (A*τ) ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ (j+2)
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / (A*τ) ≤ ε) ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g (H A) F e (e x + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
      t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, hH2⟩ :=
    exists_initialGraph_all_orders_on_native_balls hn g
  refine ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
    t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, ?_⟩
  intro f hf hcontract L hL
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hH2 f hf hcontract L hL
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hquarter hsym hdebit μ ε hμ hε
  obtain ⟨η, hη, hηquarter, u, hu, hclose, hF, hemb, himm, hmargins, hres, herr,
      hhalf, horders⟩ := hpick H A hA hsmall hquarter hsym hdebit μ ε hμ hε
  refine ⟨η, hη, hηquarter, u, hu, hclose, hF, hemb, himm, hmargins, hres, herr, hhalf, ?_⟩
  intro J
  obtain ⟨q, hq, hqr, hbound⟩ := horders J
  obtain ⟨w, hw, hshape⟩ := exists_finite_coupled_initial_shape_radius
    (initialCriticalGraph hn δ u b) hF himm (fun i : t => chartAt (E n) (i : M))
    (fun i => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) (i : M))
    K (fun i => (hblocks i).2.2.2.1) (fun i => (hblocks i).2.2.2.2) A ε hA hε J
  obtain ⟨v, hv, hposition⟩ := exists_finite_coupled_initial_position_radius
    (initialCriticalGraph hn δ u b) hF (fun i : t => chartAt (E n) (i : M))
    (fun i => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) (i : M))
    K (fun i => (hblocks i).2.2.2.1) (fun i => (hblocks i).2.2.2.2) A ε hA hε J
  refine ⟨min q (min w v), lt_min hq (lt_min hw hv), (min_le_left _ _).trans hqr, ?_⟩
  intro x e R hR hRs τ hτ hτ1 s y hy
  have hsR : (s : ℝ) ≤ R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ1 hR.le
  have hsq : (s : ℝ) ≤ q := hsR.trans (hRs.trans (min_le_left _ _))
  obtain ⟨hjet, hpos, hdef⟩ := hbound x s hsq y hy
  have hz := interior_subset ((hball x).2 s (hsq.trans hqr) y hy)
  exact ⟨hjet,
    hshape R hR (hRs.trans ((min_le_right _ _).trans (min_le_left _ _)))
      τ hτ hτ1 (chartFor x) (e x) y hz,
    hposition R hR (hRs.trans ((min_le_right _ _).trans (min_le_right _ _)))
      τ hτ hτ1 (chartFor x) (e x) y hz,
    hpos, hdef⟩

#print axioms exists_initialGraph_all_orders_coupled_shape
end CriticalEmbedding.Installation
