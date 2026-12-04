import CriticalEmbedding.Endpoint.HeightSeparation
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# A height discrepancy measured by its differential

TeX lines 3704–3710 integrate the derivative bound along paths and take the
intrinsic distance within a component. Here the intrinsic distance is the
one determined by the auxiliary Riemannian structure on the tangent bundle.
-/

open Bundle Manifold MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace CriticalEmbedding.Endpoint

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section AlongPaths

variable [∀ x : M, ENorm (TangentSpace I x)]

/-- Integral estimate on one actual smooth path. The image path joins the two
values of the same map whose differential is bounded. -/
private theorem imageChord_le_pathIntegral (e : M → V) (he : ContMDiff I 𝓘(ℝ, V) 1 e)
    {L : ℝ≥0} (hd : ∀ x (v : TangentSpace I x),
      ‖mfderiv I 𝓘(ℝ, V) e x v‖ₑ ≤ (L : ℝ≥0∞) * ‖v‖ₑ)
    {x y : M} (γ : Path x y) (hγ : CMDiff 1 γ) :
    edist (e x) (e y) ≤ (L : ℝ≥0∞) * ∫⁻ t, ‖mfderiv% γ t 1‖ₑ := by
  let ρ := γ.map he.continuous
  have hρ : CMDiff 1 ρ := he.comp hγ
  calc
    edist (e x) (e y) = riemannianEDist 𝓘(ℝ, V) (e x) (e y) :=
      IsRiemannianManifold.out _ _
    _ ≤ ∫⁻ t, ‖mfderiv% ρ t 1‖ₑ := by
      rw [riemannianEDist]
      exact biInf_le _ hρ
    _ ≤ ∫⁻ t, (L : ℝ≥0∞) * ‖mfderiv% γ t 1‖ₑ := by
      apply lintegral_mono
      intro t
      change ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (e ∘ γ) t 1‖ₑ ≤ _
      rw [mfderiv_comp t (he.mdifferentiable one_ne_zero _) (hγ.mdifferentiable one_ne_zero t)]
      exact hd _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- A strictly positive derivative bound works even at infinite distance.
For a zero bound the conclusion holds on pairs of finite intrinsic distance. -/
theorem edist_le_mul_riemannianEDist (e : M → V) (he : ContMDiff I 𝓘(ℝ, V) 1 e)
    {L : ℝ≥0} (hd : ∀ x (v : TangentSpace I x),
      ‖mfderiv I 𝓘(ℝ, V) e x v‖ₑ ≤ (L : ℝ≥0∞) * ‖v‖ₑ)
    (x y : M) (hpair : L ≠ 0 ∨ riemannianEDist I x y ≠ ⊤) :
    edist (e x) (e y) ≤ (L : ℝ≥0∞) * riemannianEDist I x y := by
  by_cases hL : L = 0
  · have hfinite := lt_top_iff_ne_top.mpr (hpair.resolve_left (not_not_intro hL))
    simp only [riemannianEDist, iInf_lt_iff, exists_prop] at hfinite
    obtain ⟨γ, hγ, _⟩ := hfinite
    simpa only [hL, ENNReal.coe_zero, zero_mul] using imageChord_le_pathIntegral e he hd γ hγ
  · rw [riemannianEDist]
    simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hL) ENNReal.coe_ne_top]
    exact le_iInf fun γ => le_iInf fun hγ => imageChord_le_pathIntegral e he hd γ hγ

end AlongPaths

section WithinComponent

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [RegularSpace M]

/-- Points in one component have finite distance for the auxiliary metric,
including on a manifold with infinitely many components. -/
theorem riemannianEDist_ne_top_of_mem_component {x y : M} (hy : y ∈ connectedComponent x) :
    riemannianEDist I x y ≠ ⊤ := by
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hcl : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hyb : y ∈ Metric.eball x ⊤ := hcl.connectedComponent_subset (by simp) hy
  change edist x y ≠ ⊤
  rw [edist_comm]
  exact (Metric.mem_eball.mp hyb).ne

/-- The componentwise Lipschitz estimate used by `injective_of_projectedHeight`
for the height discrepancy. There is no restriction on the number of components. -/
theorem norm_sub_le_of_height_derivative (e : M → V) (he : ContMDiff I 𝓘(ℝ, V) 1 e)
    {L : ℝ≥0} (hd : ∀ x (v : TangentSpace I x),
      ‖mfderiv I 𝓘(ℝ, V) e x v‖ₑ ≤ (L : ℝ≥0∞) * ‖v‖ₑ)
    {x y : M} (hy : y ∈ connectedComponent x) :
    ‖e x - e y‖ ≤ (L : ℝ) * (riemannianEDist I x y).toReal := by
  have hf := riemannianEDist_ne_top_of_mem_component (I := I) hy
  have h := edist_le_mul_riemannianEDist e he hd x y (Or.inr hf)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) h
  simpa only [← dist_edist, dist_eq_norm, ENNReal.toReal_mul, ENNReal.coe_toReal] using ht

/-- Per-increment chord estimate for the fixed physical height projection.
This supplies the `hchordStep` input to the finite-prefix budget using the
ambient differential bound and the operator norm of the chosen projection. -/
theorem projectedIncrement_chord_of_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : ℕ → M → V) (project : V →L[ℝ] W) (cost : ℕ → ℝ≥0)
    (hU : ∀ j, ContMDiff I 𝓘(ℝ, V) 1 (U j))
    (hD : ∀ j x (v : TangentSpace I x),
      ‖mfderiv I 𝓘(ℝ, V) (U j) x v‖ₑ ≤ (cost j : ℝ≥0∞) * ‖v‖ₑ)
    (j : ℕ) (x y : M) (hy : y ∈ connectedComponent x) :
    ‖project (U j x) - project (U j y)‖ ≤ (‖project‖ * (cost j : ℝ)) * (riemannianEDist I x y).toReal := by
  rw [← map_sub]
  calc
    ‖project (U j x - U j y)‖ ≤ ‖project‖ * ‖U j x - U j y‖ := project.le_opNorm _
    _ ≤ ‖project‖ * ((cost j : ℝ) * (riemannianEDist I x y).toReal) :=
      mul_le_mul_of_nonneg_left (norm_sub_le_of_height_derivative (U j) (hU j) (hD j) hy)
        (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Apply the derivative and height-value controls to the actual projection of
the proposed limit in the original target. The auxiliary metric supplies both
the distance in the reference margins and the norm in the derivative bound. -/
theorem injective_of_projectedHeight_derivative {Y : Type*} {a : ℕ}
    (F : M → Y) (project : Y → CriticalEmbedding.E a) (b : M → CriticalEmbedding.E a)
    {cb db η : ℝ} {L : ℝ≥0}
    (hb : Reference.Draft.heightMargins b (fun x y => (riemannianEDist I x y).toReal) cb db)
    (hL : (L : ℝ) < cb) (hη : 2 * η < db)
    (he : ContMDiff I 𝓘(ℝ, CriticalEmbedding.E a) 1 (fun x => project (F x) - b x))
    (hd : ∀ x (v : TangentSpace I x),
      ‖mfderiv I 𝓘(ℝ, CriticalEmbedding.E a) (fun y => project (F y) - b y) x v‖ₑ ≤
        (L : ℝ≥0∞) * ‖v‖ₑ)
    (hval : ∀ x, ‖project (F x) - b x‖ ≤ η) : Function.Injective F :=
  injective_of_projectedHeight F project b _ hb hL hη
    (fun _ _ hy => norm_sub_le_of_height_derivative _ he hd hy) hval

end WithinComponent

section PrescribedMetric

variable {n a : ℕ} {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ChartedSpace (CriticalEmbedding.E n) X] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ X]

local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IH" => 𝓘(ℝ, CriticalEmbedding.E a)

/-- Specialize the intrinsic-distance argument to an explicitly supplied smooth
metric on the closed source. The same metric determines the component distance
and the source norm in the differential bound. -/
theorem injective_of_height_for_metric
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : X → Type _))
    (F : X → Y) (project : Y → CriticalEmbedding.E a) (b : X → CriticalEmbedding.E a)
    {cb db η : ℝ} {L : ℝ≥0} :
    letI : RiemannianBundle (TangentSpace IM : X → Type _) := ⟨g.toRiemannianMetric⟩
    Reference.Draft.heightMargins b (fun x y => (riemannianEDist IM x y).toReal) cb db →
      (L : ℝ) < cb → 2 * η < db → ContMDiff IM IH 1 (fun x => project (F x) - b x) →
      (∀ x (v : TangentSpace IM x), ‖mfderiv IM IH (fun y => project (F y) - b y) x v‖ₑ ≤
        (L : ℝ≥0∞) * ‖v‖ₑ) →
      (∀ x, ‖project (F x) - b x‖ ≤ η) → Function.Injective F := by
  let : RiemannianBundle (TangentSpace IM : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (CriticalEmbedding.E n) (TangentSpace IM : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  intro hb hL hη he hd hval
  exact injective_of_projectedHeight_derivative F project b hb hL hη he hd hval

end PrescribedMetric

end CriticalEmbedding.Endpoint
