import CriticalEmbedding.Installation.NativeResidual
import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.Reference.InterfaceDraft
import CriticalEmbedding.Installation.NativeMetricCover

/-!
# From the original prescribed metric to the numerical first-jet class

TeX 2225–2247 and 2251–2287.  A bound for the true original residual, together
with coordinate bounds for the same prescribed metric, bounds the actual
native first derivative from above and below.  The native radius cancels;
neither the independent metric nor the physical map is replaced.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Installation.NativeEllipticity

open FirstJetClass

private theorem firstJets_of_quadratic_error
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (q : X → ℝ) {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hmetric : ∀ v, a^2 * ‖v‖^2 ≤ q v ∧ q v ≤ B^2 * ‖v‖^2)
    (herr : ∀ v, |q v - ‖T v‖^2| ≤ (1/2 : ℝ) * q v) :
    T ∈ firstJets (2*B) (a/2) := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound T (by positivity)
    intro v
    have h := (abs_le.mp (herr v)).1
    have hm := (hmetric v).2
    have hs : ‖T v‖^2 ≤ (2*B*‖v‖)^2 := by
      nlinarith [sq_nonneg (B*‖v‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs
  · intro v
    have h := (abs_le.mp (herr v)).2
    have hm := (hmetric v).1
    have hs : ((a/2)*‖v‖)^2 ≤ ‖T v‖^2 := by
      nlinarith [sq_nonneg (a*‖v‖)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The independently prescribed metric and the actual residual produce the
claimed numerical class for the derivative of the actual centered map. -/
theorem native_firstJets_of_original_residual
    (g : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) :
    let z := c + (s : ℝ) • y
    let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    (∀ v : E n, a^2 * ‖v‖^2 ≤ g.inner (e.symm z) (D v) (D v) ∧
      g.inner (e.symm z) (D v) (D v) ≤ B^2 * ‖v‖^2) →
    (∀ v : E n, |originalResidual g F (e.symm z) (D v) (D v)| ≤
      (1/2 : ℝ) * g.inner (e.symm z) (D v) (D v)) →
    fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y ∈ firstJets (2*B) (a/2) := by
  intro z D hmetric herr
  apply firstJets_of_quadratic_error _ (fun v => g.inner (e.symm z) (D v) (D v)) hB ha hmetric
  intro v
  have hid : g.inner (e.symm z) (D v) (D v) -
      ‖fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y v‖^2 =
      originalResidual g F (e.symm z) (D v) (D v) := by
    simpa only [real_inner_self_eq_norm_sq] using
      native_originalResidual_apply g F hF e he c s y hy v v
  exact (congrArg abs hid).trans_le (herr v)

/-- The H2 strict error and the full signed debit together give a bound on
the original residual.  The reduced metric is compared to the same original
metric, and the zero tangent vector is handled directly. -/
theorem original_residual_half_bound_of_debit
    (g g' : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
    (H : Phase1.CovariantTwoTensorField n M) (κ η : ℝ) (hsmall : κ + η ≤ 1/2)
    (hcomp : ∀ x v, g'.inner x v v ≤ g.inner x v v)
    (hH : ∀ x v, |H x v v| ≤ κ * g'.inner x v v)
    (herr : ∀ x v, v ≠ 0 →
      0 < originalResidual g F x v v - H x v v ∧
        originalResidual g F x v v - H x v v < η * g'.inner x v v) :
    ∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v := by
  intro x v
  by_cases hv : v = 0
  · simp [hv]
  · have h := herr x v hv
    calc
      |originalResidual g F x v v| =
          |H x v v + (originalResidual g F x v v - H x v v)| := by congr 1; ring
      _ ≤ |H x v v| + |originalResidual g F x v v - H x v v| := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (H x v v) (originalResidual g F x v v - H x v v)
      _ ≤ κ * g'.inner x v v + η * g'.inner x v v :=
        add_le_add (hH x v) (by rw [abs_of_pos h.1]; exact h.2.le)
      _ = (κ+η) * g'.inner x v v := by ring
      _ ≤ (1/2 : ℝ) * g.inner x v v :=
        mul_le_mul hsmall (hcomp x v) (g'.pos x v hv).le (by norm_num)

/-- The metric and a fixed finite chart menu determine the numerical class
before any later physical map, native center, or positive native radius.
Membership is proved from the actual original residual, rather than supplied
as a certificate for each map. -/
theorem exists_finite_native_firstJetClass {ι : Type*} [Finite ι]
    (g : Reference.Draft.Metric n M) (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target) :
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) →
      ∀ i (c : E n) (s : {r : ℝ // 0 < r}) (y : E n), c + (s : ℝ) • y ∈ K i →
        fderiv ℝ (nativePosition (F ∘ ((e i).symm : E n → M)) c s) y ∈ firstJets B a := by
  obtain ⟨B, hB, a, ha, hmetric⟩ := exists_finite_native_metric_bounds g e he K hK hKe
  refine ⟨2*B, by positivity, a/2, by positivity, ?_⟩
  intro F hF herr i c s y hy
  apply native_firstJets_of_original_residual g F hF (e i) (he i) c s y
    (hKe i hy) hB.le ha.le
  · exact hmetric i (c + (s : ℝ) • y) hy
  · intro v
    exact herr _ _

/-- A closed source and its independently given metric produce a real finite
physical cover and one numerical first-jet class for all later admissible
maps.  Both the physical cover and the constants precede those maps. -/
theorem exists_covering_native_firstJetClass [CompactSpace M] [T2Space M]
    (g : Reference.Draft.Metric n M) :
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
      (∀ x : M, ∃ i : t, x ∈ interior (P i) ∧ chartAt (E n) (i : M) x ∈ interior (K i)) ∧
      ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ F : M → E (criticalDim n),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F →
        (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) →
        ∀ (i : t) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n), c + (s : ℝ) • y ∈ K i →
          fderiv ℝ (nativePosition (F ∘ ((chartAt (E n) (i : M)).symm : E n → M)) c s) y ∈
            firstJets B a := by
  obtain ⟨t, P, K, hblocks, hcover, B, hB, a, ha, hmetric⟩ :=
    exists_covering_native_metric_bounds g
  refine ⟨t, P, K, hblocks, hcover, 2*B, by positivity, a/2, by positivity, ?_⟩
  intro F hF herr i c s y hy
  apply native_firstJets_of_original_residual g F hF (chartAt (E n) (i : M))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E n)) (i : M)) c s y
    ((hblocks i).2.2.2.2 hy) hB.le ha.le
  · exact hmetric i (c + (s : ℝ) • y) hy
  · intro v
    exact herr _ _

#print axioms native_firstJets_of_original_residual
#print axioms original_residual_half_bound_of_debit
#print axioms exists_finite_native_firstJetClass
#print axioms exists_covering_native_firstJetClass

end CriticalEmbedding.Installation.NativeEllipticity
