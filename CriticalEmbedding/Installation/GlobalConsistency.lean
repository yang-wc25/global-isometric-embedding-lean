import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.NativeResidual
import CriticalEmbedding.Installation.NormalStrain
import CriticalEmbedding.Installation.NormalColumns

/-!
Global and native residuals for the initial height graph and for arbitrary
physical maps, TeX 2228–2241 and 2251–2307. The horizontal
placement comes from the upstream approximation contract for the debited
reference metric. The column bound uses the prescribed first-jet class.
-/

set_option autoImplicit false

noncomputable section
open Set Filter Bundle Manifold Topology GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.GlobalConsistency

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The horizontal approximation contract supplies one placement for the
selected amplitude and accuracy. Its height graph has the strict physical
error bound and the bilinear identity in every subsequent native chart. -/
theorem one_graph_all_native_charts [CompactSpace M] (hn : 7 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
      0 < A → A < A₀ → K * A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
      (∀ x v, |H A x v v| ≤ K * A^2 * g'.inner x v v) →
      ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
      (∀ x, ‖u x - f x‖ ≤ C * A) ∧
      let F := initialCriticalGraph hn δ u b
      IsEmbedding F ∧ (∀ x v, v ≠ 0 →
        let err := originalResidual g F x v v - H A x v v
        0 < err ∧ err < η * g'.inner x v v) ∧
      ∀ (e : OpenPartialHomeomorph M (E n)), e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M →
      ∀ (c : E n) (s : {r : ℝ // 0 < r}) (y : E n), c + (s : ℝ) • y ∈ e.target →
      ∀ v w : E n,
        let z := c + (s : ℝ) • y
        let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
        g.inner (e.symm z) (D v) (D w) - inner ℝ (DF v) (DF w) =
          g'.inner (e.symm z) (D v) (D w) - inducedMetric (I := 𝓘(ℝ, E n)) u (e.symm z) (D v) (D w) := by
  obtain ⟨A₀, C, hA₀, hC, h⟩ := initialCriticalGraph_singleWitness hn hδ b hb hbInj g g'
    hbase f hf hH2 K hK
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hρ hS hB η hη
  obtain ⟨u, _, _, hclose, _, hF, hemb, _, hres, herr⟩ :=
    h H A hA hsmall hρ hS hB η hη
  refine ⟨u, hclose, hemb, herr, ?_⟩
  intro e he c s y hy v w
  exact (native_originalResidual_apply g _ hF e he c s y hy v w).trans (hres _ _ _)

/-- The difference of two native residuals for the same physical map is
the pullback of the difference of the two independently prescribed metrics. -/
theorem independent_metrics_same_map (g₁ g₂ : Reference.Draft.Metric n M)
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (v w : E n) :
    let z := c + (s : ℝ) • y
    let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    originalResidual g₁ F (e.symm z) (D v) (D w) - originalResidual g₂ F (e.symm z) (D v) (D w) =
      g₁.inner (e.symm z) (D v) (D w) - g₂.inner (e.symm z) (D v) (D w) := by
  have h₁ := native_originalResidual_apply g₁ F hF e he c s y hy v w
  have h₂ := native_originalResidual_apply g₂ F hF e he c s y hy v w
  dsimp only at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- For a fixed original metric, the physical normal displacement changes
the residual by the linear second-form term minus its full quadratic Gram
term, both evaluated on the original pair of tangent vectors. -/
theorem original_residual_normal_step [BoundarylessManifold 𝓘(ℝ, E n) M]
    (g : Reference.Draft.Metric n M) (F Z : M → E (criticalDim n)) (x : M)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (hZ : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) 1 Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ normalSpace (I := 𝓘(ℝ, E n)) F y)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    originalResidual g (F + Z) x v w - originalResidual g F x v w =
      2 * inner ℝ ((trueSecondForm (I := 𝓘(ℝ, E n)) F hF x
        (symmetricSquareProduct (TangentSpace 𝓘(ℝ, E n) x) v w) : E (criticalDim n))) (Z x) -
      inducedMetric (I := 𝓘(ℝ, E n)) Z x v w := by
  change (g.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) (F + Z) x v w) -
    (g.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) F x v w) = _
  linarith only [NormalStrain.inducedMetric_increment_trueSecondForm F Z x hF hZ hn v w]

/-- On the unit bounds displayed below, one constant controls the actual
spatial derivative of the divided transported column. The constant precedes
the actual chart maps, local column, point and positive scale. -/
theorem common_column_constant (B a : ℝ) (ha : 0 < a) (m p : ℕ) :
    ∃ C > 0, ∀ (f u : E m → E p) (Ω : Set (E m)), IsOpen Ω →
      ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ FirstJetClass.firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ‖fderiv ℝ u x‖ ≤ a / 6 → ‖fderiv ℝ u x‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 →
      ∀ ν : E m → E p, DifferentiableAt ℝ ν x → ‖ν x‖ ≤ 1 → ‖fderiv ℝ ν x‖ ≤ 1 →
      (∀ᶠ y in 𝓝 x, ν y ∈ PolarGap.firstJetNormal (fderiv ℝ f y)) →
      ‖fderiv ℝ (NormalColumns.actualColumnResponse f u μ ν) x‖ ≤ C := by
  obtain ⟨C₁, h₁, C₂, h₂, hb⟩ :=
    NormalColumns.exists_uniform_actual_column_bounds (E := E m) (F := E p) B a ha
  refine ⟨C₂ + 2 * C₁, by positivity, ?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hdu hu1 hf2 hu2 ν hν hv hdv hn
  have h := (hb f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hdu ν hν hn).2.2
  calc
    _ ≤ _ := h
    _ ≤ (C₂ * 1 * 1 + C₁ * 1) * 1 + (C₁ * 1) * 1 := by gcongr
    _ = _ := by ring

#print axioms one_graph_all_native_charts
#print axioms independent_metrics_same_map
#print axioms original_residual_normal_step
#print axioms common_column_constant
end CriticalEmbedding.Installation.GlobalConsistency
