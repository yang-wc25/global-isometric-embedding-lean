import CriticalEmbedding.Installation.UniformInitialGraph
import CriticalEmbedding.Installation.NativeResidualNorm

/-!
# Choosing H2 accuracy and then one radius for the same actual initial graph

TeX 2278–2307: the zero-order discrepancy is paid by the H2 accuracy;
only after that one map is fixed does shrinking the terminal radius pay
the positive discrepancy derivatives and the divided slow Hessians.
The coefficients below are those of the original prescribed metric minus
the actual Gram and the actual signed debit, in both inverse-chart slots.

The fixed height, its two global margins, the physical cover and its
numerical first-jet class all precede the horizontal H2 inputs.  H2 and
the actual H5 debit remain upstream producers, not new axioms.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

set_option synthInstance.maxHeartbeats 120000 in
/-- H2 accuracy is chosen from the requested normalized tolerance before
selecting the actual map.  One later positive radius simultaneously controls
the full zero-through-J bilinear residual and the same graph's higher jets.
The initial graph has the original critical target, and all its later native
representatives use that one global map. -/
theorem exists_uniform_initial_heightGraph_all_orders (hn : 7 ≤ n)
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
      (∀ x : M, ∃ i : t, x ∈ interior (P i) ∧
        chartAt (E n) (i : M) x ∈ interior (K i)) ∧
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
          ∀ J : ℕ, ∃ s₀ > (0 : ℝ), ∀ (i : t) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ s₀ →
            ∀ c y : E n, c + (s : ℝ) • y ∈ K i →
              fderiv ℝ (nativePosition
                (F ∘ ((chartAt (E n) (i : M)).symm : E n → M)) c s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition
                  (F ∘ ((chartAt (E n) (i : M)).symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g (H A) F (chartAt (E n) (i : M))
                  (c + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
      t, P, K, hblocks, hcover, B, hB, a, ha, hchoose⟩ :=
    exists_uniform_initial_heightGraph hn g
  let e (i : t) := chartAt (E n) (i : M)
  have he (i : t) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E n)) (i : M)
  have hK (i : t) : IsCompact (K i) := (hblocks i).2.2.2.1
  have hKe (i : t) : K i ⊆ (e i).target := (hblocks i).2.2.2.2
  obtain ⟨B₀, _, a₀, _, hmetric⟩ := exists_finite_native_metric_bounds g e he K hK hKe
  refine ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
    t, P, K, hblocks, hcover, B, hB, a, ha, ?_⟩
  intro f hf hH2 L hL
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hchoose f hf hH2 L hL
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hA₀ hdebitSmall hS hdebit μ ε hμ hε
  let η := min (1/4 : ℝ) (ε * μ^2 / (B₀^2 + 1))
  have hden : 0 < B₀^2 + 1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (div_pos (mul_pos hε (sq_pos_of_pos hμ)) hden)
  have hηquarter : η ≤ 1/4 := min_le_left _ _
  have hbudget : η * B₀^2 / μ^2 ≤ ε := by
    have ht : η * (B₀^2+1) ≤ ε * μ^2 :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    nlinarith [hη.le]
  obtain ⟨u, hu, hclose, hF, hemb, himm, hmargins, hres, herr, hhalf, hclass⟩ :=
    hpick H A hA hA₀ (by linarith) hS hdebit η hη (by linarith)
  let F := initialCriticalGraph hn δ u b
  have herr' (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) (hv : v ≠ 0) :
      let q := g.inner x v v - H A x v v - inducedMetric (I := 𝓘(ℝ, E n)) F x v v
      0 < q ∧ q < η * g.inner x v v := by
    have hid : g.inner x v v - H A x v v - inducedMetric (I := 𝓘(ℝ, E n)) F x v v =
        originalResidual g F x v v - H A x v v := by
      change _ = (g.inner x v v - inducedMetric (I := 𝓘(ℝ, E n)) F x v v) - H A x v v
      ring
    dsimp only
    rw [hid]
    exact ⟨(herr x v hv).1, (herr x v hv).2.2⟩
  refine ⟨η, hη, hηquarter, u, hu, hclose, hF, hemb, himm, hmargins,
    hres, herr, hhalf, ?_⟩
  intro J
  obtain ⟨s₀, hs₀, hs⟩ := exists_finite_initialSlowDefect_all_orders g g
    (fun _ _ => le_rfl) (H A) hS F hF e he K hK hKe hη.le hμ hε hbudget
    (fun i z hz v => (hmetric i z hz v).2) herr' J
  refine ⟨s₀, hs₀, ?_⟩
  intro i s hsSmall c y hy
  exact ⟨hclass i c s y hy, hs i s hsSmall c y hy⟩

#print axioms exists_uniform_initial_heightGraph_all_orders

end CriticalEmbedding.Installation
