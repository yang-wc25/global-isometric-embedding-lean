import CriticalEmbedding.Installation.NativeJets

/-!
# One small radius for the two slow terms

In TeX 2273–2288 the physical map, slow tensor coefficients and slope have
already been chosen. Compactness bounds their physical derivatives. A finite
sum of these constants then gives one radius for all prescribed positive
orders; the slow residual itself can have a nonzero value at order zero.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For the fixed global map and a fixed smooth field of physical coefficients
on the same inverse chart, choose a single radius after the slope, tolerance
and finite order. Every smaller positive radius controls the divided position
derivatives starting at order two and the normalized tensor derivatives
starting at order one. Only the physical point being differentiated must lie
in the compact chart block. -/
theorem exists_native_slow_radius
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (R : E n → W) (hR : ContDiffOn ℝ ∞ R e.target)
    (K : Set (E n)) (hK : IsCompact K) (hKe : K ⊆ e.target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ s₀ →
      ∀ (c y : E n), c + (s : ℝ) • y ∈ K →
        (∀ k, 2 ≤ k → k ≤ J →
          ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
        (∀ j, 1 ≤ j → j ≤ J →
          ‖iteratedFDeriv ℝ j (fun z => (μ ^ 2)⁻¹ • R (c + (s : ℝ) • z)) y‖ ≤ ε) := by
  let Q := fun z => (μ ^ 2)⁻¹ • R z
  have hQ : ContDiffOn ℝ ∞ Q e.target := contDiffOn_const.smul hR
  obtain ⟨C, hC, hFbound⟩ := exists_native_chart_jet_bounds F hF e he K hK hKe
  obtain ⟨D, hD, hRbound⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK e.open_target hKe Q hQ
  let B := ∑ i ∈ Finset.range (J + 1), (C i / μ + D i)
  have hnonneg (i : ℕ) : 0 ≤ C i / μ + D i := add_nonneg (div_nonneg (hC i) hμ.le) (hD i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hnonneg i)
  have hsum (i : ℕ) (hi : i ≤ J) : C i / μ + D i ≤ B :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr (by omega))
  have hplus : 0 < B + 1 := by linarith
  refine ⟨min 1 (ε / (B + 1)), lt_min zero_lt_one (div_pos hε hplus), ?_⟩
  intro s hs c y hy
  have hs1 : (s : ℝ) ≤ 1 := hs.trans (min_le_left _ _)
  have hsB : (s : ℝ) * B ≤ ε := calc
    _ ≤ (s : ℝ) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) s.property.le
    _ ≤ ε := (le_div_iff₀ hplus).mp (hs.trans (min_le_right _ _))
  have small (j : ℕ) (hj : 1 ≤ j) (A : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
      (s : ℝ) ^ j * A ≤ ε := by
    have hpow : (s : ℝ) ^ j ≤ s :=
      by simpa only [pow_one] using pow_le_pow_of_le_one s.property.le hs1 hj
    exact (mul_le_mul hpow hAB hA s.property.le).trans hsB
  constructor
  · intro k hk hkJ
    cases k with
    | zero => omega
    | succ m =>
      calc
        _ ≤ ((s : ℝ) ^ m * C (m + 1)) / μ :=
          div_le_div_of_nonneg_right (hFbound c s m y hy) hμ.le
        _ = (s : ℝ) ^ m * (C (m + 1) / μ) := mul_div_assoc ..
        _ ≤ ε := small m (by omega) _ (div_nonneg (hC _) hμ.le)
          ((le_add_of_nonneg_right (hD _)).trans (hsum _ hkJ))
  · intro j hj hjJ
    have hdil := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      Q c (inv_ne_zero s.property.ne') j y
    simp only [inv_inv] at hdil
    change ‖iteratedFDeriv ℝ j (fun z => Q (c + (s : ℝ) • z)) y‖ ≤ ε
    rw [hdil, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.property.le _)]
    exact (mul_le_mul_of_nonneg_left (hRbound j _ hy) (pow_nonneg s.property.le _)).trans
      (small j hj _ (hD _) ((le_add_of_nonneg_left (div_nonneg (hC _) hμ.le)).trans (hsum _ hjJ)))

/-- A finite family of genuine chart blocks shares one radius. The global map
and slope are the same in every chart, and the coefficient representatives are
fixed before the radius. An empty index type is allowed. -/
theorem exists_finite_native_slow_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (R : ι → E n → W) (hR : ∀ i, ContDiffOn ℝ ∞ (R i) (e i).target)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ s₀ →
      ∀ (c y : E n), c + (s : ℝ) • y ∈ K i →
        (∀ k, 2 ≤ k → k ≤ J →
          ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((e i).symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
        (∀ j, 1 ≤ j → j ≤ J →
          ‖iteratedFDeriv ℝ j (fun z => (μ ^ 2)⁻¹ • R i (c + (s : ℝ) • z)) y‖ ≤ ε) := by
  classical
  choose r hr hbound using fun i =>
    exists_native_slow_radius F hF (e i) (he i) (R i) (hR i) (K i) (hK i) (hKe i) μ ε hμ hε J
  obtain ⟨δ, hδ, hmin⟩ := (Set.finite_range r).isCompact.exists_forall_le' (f := id)
    (a := (0 : ℝ)) continuousOn_id (by rintro _ ⟨i, rfl⟩; exact hr i)
  exact ⟨δ, hδ, fun i s hs c y hy => hbound i s (hs.trans (hmin (r i) ⟨i, rfl⟩)) c y hy⟩

/-- The actual Euclidean Gram as a continuous real bilinear coefficient. -/
def nativeChartGramForm (A : E n →L[ℝ] E N) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSesqForm A).comp A

set_option synthInstance.maxHeartbeats 100000 in
/-- The slow chart residual may be instantiated with a metric coefficient
minus the actual differential Gram of the chosen horizontal map. Its
smoothness follows from the original map and coefficient on the chart. -/
theorem contDiffOn_slow_chart_metric_defect
    (u : M → E N) (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ u)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (t : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (ht : ContDiffOn ℝ ∞ t e.target) :
    let D := fderiv ℝ (u ∘ (e.symm : E n → M))
    ContDiffOn ℝ ∞ (fun z => t z - nativeChartGramForm (D z)) e.target := by
  let f := u ∘ (e.symm : E n → M)
  have hchart : ContDiffOn ℝ ∞ f e.target := fun z hz =>
    (((hu (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) e.target := hchart.fderiv_of_isOpen e.open_target (by simp)
  let L : (E n →L[ℝ] E N) →L[ℝ] E N →L[ℝ] E n →L[ℝ] ℝ := ContinuousLinearMap.toSesqForm
  have hlin : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (n := ∞) (E := E n →L[ℝ] E N) (F := E N →L[ℝ] E n →L[ℝ] ℝ) L
  have hL : ContDiffOn ℝ ∞ (fun z => L (fderiv ℝ f z)) e.target :=
    ContDiff.fun_comp_contDiffOn (g := L) hlin hD
  exact ht.sub (hL.clm_comp hD)

/-- Evaluation of the continuous bilinear coefficient used in the preceding
smoothness theorem is the physical metric value minus the actual Gram. -/
theorem slow_chart_metric_defect_apply
    (t : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (f : E n → E N) (z v w : E n) :
    (t z - nativeChartGramForm (fderiv ℝ f z)) v w =
      t z v w - inner ℝ (fderiv ℝ f z v) (fderiv ℝ f z w) := rfl

#print axioms exists_native_slow_radius
#print axioms exists_finite_native_slow_radius
#print axioms contDiffOn_slow_chart_metric_defect
#print axioms slow_chart_metric_defect_apply

end CriticalEmbedding.Installation
