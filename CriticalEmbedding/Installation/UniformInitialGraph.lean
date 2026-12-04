import CriticalEmbedding.Installation.ReserveInitialGraph
import CriticalEmbedding.Installation.NativeEllipticity
import CriticalEmbedding.Reference.HeightExistence

/-!
# One actual initial graph with margins fixed by the prescribed metric

TeX 217–231, 295–317, 2225–2247 and 2251–2287.  The actual controlled-height
embedding is produced from compactness.  The independent metric then fixes
its reserve, two global height margins, a real finite physical chart cover,
and a numerical first-jet class before the later H2 inputs or native radii.

The proof chooses the H2 witness only once.  Both residual comparisons, the
embedding, the height margins, and every native derivative bound concern
that same physical graph.  The H2 approximation producer remains explicit;
this theorem does not assert the paper's unconditional Theorem 1.  The bound
`n ≥ 7` only allocates the height coordinates in the critical target.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The height and all fixed reference margins are actual outputs.  Only the
horizontal H2 contract, the signed debit and their quantitative smallness are
later inputs.  No chart-dependent or separately selected map is used. -/
theorem exists_uniform_initial_heightGraph (hn : 7 ≤ n)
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
        0 < A → A < A₀ → L * A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ L * A^2 * g'.inner x v v) →
        ∀ η : ℝ, 0 < η → L * A^2 + η ≤ 1/2 →
        ∃ u : M → E (2*n-1),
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
          ∀ (i : t) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n),
            c + (s : ℝ) • y ∈ K i →
            fderiv ℝ (nativePosition
              (F ∘ ((chartAt (E n) (i : M)).symm : E n → M)) c s) y ∈
              FirstJetClass.firstJets B a := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd⟩ := Reference.heightExists_of_compact (n := n) (M := M)
  obtain ⟨δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp, hchoose⟩ :=
    exists_reserved_singleWitness hn g b hb hi.injective hd
  obtain ⟨t, P, K, hblocks, hcover, B, hB, a, ha, hclass⟩ :=
    NativeEllipticity.exists_covering_native_firstJetClass g
  refine ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
    t, P, K, hblocks, hcover, B, hB, a, ha, ?_⟩
  intro f hf hH2 L hL
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hchoose f hf hH2 L hL
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hA₀ hρ hS hdebit η hη hsmall
  obtain ⟨u, hu, hclose, hF, hemb, himm, hmargins, hres, herr, _⟩ :=
    hpick H A hA hA₀ hρ hS hdebit η hη
  have hhalf := NativeEllipticity.original_residual_half_bound_of_debit
    g g' (initialCriticalGraph hn δ u b) (H A) (L*A^2) η hsmall
    (fun x v => (hcomp x v).2) hdebit
    (fun x v hv => ⟨(herr x v hv).1, (herr x v hv).2.1⟩)
  exact ⟨u, hu, hclose, hF, hemb, himm, hmargins, hres, herr, hhalf,
    hclass _ hF hhalf⟩

#print axioms exists_uniform_initial_heightGraph

end CriticalEmbedding.Installation
