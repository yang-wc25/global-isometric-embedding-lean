import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.NativeResidual
import CriticalEmbedding.Reference.HeightCharts
import CriticalEmbedding.Reference.MetricReserve

/-!
# The prescribed metric fixes the height reserve before horizontal placement

TeX 217–231, 295–317 and 2228–2241.  Starting with the independently supplied
metric and a supplied actual smooth injective height immersion, choose its
positive scale, the actual reduced metric and the two height margins.  These
choices precede every later horizontal map, debit, accuracy and native chart.

The second theorem consumes the explicit H2 approximation contract.  Neither
the controlled-dimension height producer nor that contract is proved here.
The inequality n ≥ 7 only provides room for the height coordinates.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Topology GlobalEmbedding.Paper
open scoped ContDiff Manifold

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The same given metric supplies both the true height Gram subtraction and
the intrinsic distance in the height margins.  The two positive margins hold
for every horizontal placement, including placements chosen later by H2. -/
theorem exists_initial_height_reserve (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b)
    (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      (∀ x v, g'.inner x v v ≤ g.inner x v v) ∧
      ∀ u : M → E (2*n-1),
        Reference.Draft.heightMargins (initialCriticalGraph hn δ u b) d cb db := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨δ, hδ, g', hbase, hlower⟩ := Reference.exists_reserved_height_metric g b hb
  obtain ⟨cb, db, hm⟩ := Reference.exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) hi hd
  refine ⟨δ, hδ, g', δ*cb, δ*db, mul_pos hδ hm.1, mul_pos hδ hm.2.1,
    hbase, hlower, ?_, ?_⟩
  · intro x v
    rw [hbase]
    apply sub_le_self _
    apply mul_nonneg (sq_nonneg δ)
    simp only [inducedMetric_apply, innerₗ_apply_apply]
    exact real_inner_self_nonneg
  · intro u
    exact initialCriticalGraph_heightMargins hn hδ u hm

/-- One actual H2 witness, with the reserve already chosen from the original
metric.  Its strict error is compared to both reference metrics, and its exact
bilinear residual identity holds in every subsequently chosen native chart.
The H2 contract remains an explicit upstream input. -/
theorem exists_reserved_singleWitness (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b)
    (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v ∧
        g'.inner x v v ≤ g.inner x v v) ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f → ∀ K : ℝ, 0 ≤ K →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
        0 < A → A < A₀ → K * A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ K * A^2 * g'.inner x v v) →
        ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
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
          ∀ e : OpenPartialHomeomorph M (E n),
            e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M →
          ∀ (c : E n) (s : {r : ℝ // 0 < r}) (y : E n),
            c + (s : ℝ) • y ∈ e.target → ∀ v w : E n,
            let z := c + (s : ℝ) • y
            let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
            let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
            g.inner (e.symm z) (D v) (D w) - inner ℝ (DF v) (DF w) =
              g'.inner (e.symm z) (D v) (D w) -
                inducedMetric (I := 𝓘(ℝ, E n)) u (e.symm z) (D v) (D w) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨δ, hδ, g', cb, db, hcb, hdb, hbase, hlower, hupper, hm⟩ :=
    exists_initial_height_reserve hn g b hb hi hd
  refine ⟨δ, hδ, g', cb, db, hcb, hdb, hbase,
    fun x v => ⟨hlower x v, hupper x v⟩, ?_⟩
  intro f hf hH2 K hK
  obtain ⟨A₀, C, hA₀, hC, hchoose⟩ :=
    initialCriticalGraph_singleWitness hn hδ b hb hi g g' hbase f hf hH2 K hK
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hρ hS hB η hη
  obtain ⟨u, hu, _, hclose, _, hF, hemb, himm, hres, herr⟩ :=
    hchoose H A hA hsmall hρ hS hB η hη
  refine ⟨u, hu, hclose, hF, hemb, himm, hm u, hres, ?_, ?_⟩
  · intro x v hv
    exact ⟨(herr x v hv).1, (herr x v hv).2,
      (herr x v hv).2.trans_le (mul_le_mul_of_nonneg_left (hupper x v) hη.le)⟩
  · intro e he c s y hy v w
    exact (native_originalResidual_apply g _ hF e he c s y hy v w).trans (hres _ _ _)

#print axioms exists_initial_height_reserve
#print axioms exists_reserved_singleWitness

end CriticalEmbedding.Installation
