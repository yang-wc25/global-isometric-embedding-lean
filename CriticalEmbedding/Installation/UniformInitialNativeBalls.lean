import CriticalEmbedding.Installation.UniformInitialJets
import CriticalEmbedding.Installation.UniformInitialChartRadius

/-!
# All orders of the same initial graph on complete native unit balls

The positive geometric radius and the selected chart at every point come
from the physical cover before any horizontal approximation. For each
derivative order the same map then admits a common terminal radius.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

set_option synthInstance.maxHeartbeats 120000 in
/-- One H2 witness gives the true embedding, the original height margins,
and the divided position and tensor estimates on every smaller native unit
ball. The chart at a point remains fixed as the scale or jet order varies. -/
theorem exists_initialGraph_all_orders_on_native_balls (hn : 7 ≤ n)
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
            ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ s₀ → ∀ y : E n, ‖y‖ ≤ 1 →
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g (H A) F e (e x + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
      t, P, K, hblocks, hcover, B, hB, a, ha, hH2⟩ :=
    exists_uniform_initial_heightGraph_all_orders hn g
  obtain ⟨r, hr, chartFor, hball⟩ := exists_uniform_chart_block_radius
    (fun i : t => chartAt (E n) (i : M)) P K (fun i => (hblocks i).2.1) hcover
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
  obtain ⟨q, hq, hbound⟩ := horders J
  refine ⟨min r q, lt_min hr hq, min_le_left _ _, ?_⟩
  intro x e s hs y hy
  exact hbound (chartFor x) s (hs.trans (min_le_right _ _)) _ y
    (interior_subset ((hball x).2 s (hs.trans (min_le_left _ _)) y hy))

#print axioms exists_initialGraph_all_orders_on_native_balls

end CriticalEmbedding.Installation
