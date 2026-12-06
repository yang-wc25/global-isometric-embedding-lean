import GlobalEmbedding.Paper.IncrementsCoordinateMetricVariation
import GlobalEmbedding.Paper.IncrementsCoordinateGramGeometry
import GlobalEmbedding.Paper.FixedChartNormalRange

/-! # Metric change of an actual normal displacement

On a Euclidean chart the original coordinate function is `F`, with displacement
`Z` normal to its true first jet on a neighborhood. The two mixed Gram terms
are differentiated on this neighborhood. All quadratic terms of the finite
displacement, including derivatives of a variable scalar amplitude, are retained.
-/

noncomputable section

open Filter Manifold GlobalEmbedding.Paper
open scoped Topology ContDiff

namespace CriticalEmbedding.Installation.NormalStrain

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- Evaluate the original induced metric on the indicated coordinate vectors. -/
abbrev coordinateGram (F : D → V) (x v w : D) : ℝ :=
  inducedMetric (I := 𝓘(ℝ, D)) F x
    ((tangentSpaceCastModel 𝓘(ℝ, D) x).symm v)
    ((tangentSpaceCastModel 𝓘(ℝ, D) x).symm w)

private theorem coordinateGram_eq (F : D → V) (x v w : D) :
    coordinateGram F x v w = inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [coordinateGram, inducedMetric_apply, mfderiv_eq_fderiv]
  rfl

/-- The differentiated constraint follows from normality on an actual
neighborhood. No derivative constraint on the displacement is imposed. -/
theorem normal_pairing_fderiv_zero (F Z : D → V) (x v : D)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    fderiv ℝ (fun y => inner ℝ (fderiv ℝ F y v) (Z y)) x = 0 := by
  have h : (fun y => inner ℝ (fderiv ℝ F y v) (Z y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hn] with y hy
    exact hy (fderiv ℝ F y v) ⟨v, rfl⟩
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

/-- Both mixed Gram terms reduce to the pairing with the actual Hessian.
The coordinate variation theorem differentiates each lowered pairing and uses
the symmetry of the second Fréchet derivative of the same C² map. -/
theorem mixed_terms_hessian (F Z : D → V) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : DifferentiableAt ℝ Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    inner ℝ (fderiv ℝ F x v) (fderiv ℝ Z x w) +
      inner ℝ (fderiv ℝ Z x v) (fderiv ℝ F x w) =
      -(2 * inner ℝ (fderiv ℝ (fderiv ℝ F) x v w) (Z x)) := by
  have hm := increments_metric_variation_lowered_pairings F Z x v w hF hZ
  rw [(increments_inducedMetric_hasDerivAt F Z x v w
    (hF.differentiableAt (by norm_num)) hZ).deriv,
      normal_pairing_fderiv_zero F Z x w hn, normal_pairing_fderiv_zero F Z x v hn] at hm
  simpa using hm

/-- Exact finite Gram change. The quadratic term uses the entire differential
of the physical displacement, evaluated independently on both vectors. -/
theorem metric_increment_hessian (F Z : D → V) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : DifferentiableAt ℝ Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + Z) x v w - coordinateGram F x v w =
      -(2 * inner ℝ (fderiv ℝ (fderiv ℝ F) x v w) (Z x)) +
        coordinateGram Z x v w := by
  have hm := mixed_terms_hessian F Z x v w hF hZ hn
  simp only [coordinateGram_eq, fderiv_add (hF.differentiableAt (by norm_num)) hZ,
    add_apply, inner_add_left, inner_add_right]
  linarith

private theorem hessian_pairing_eq_projected (F : D → V) (x v w : D) (z : V)
    (hz : z ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ) :
    inner ℝ (fderiv ℝ (fderiv ℝ F) x v w) z =
      inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) z := by
  have h := Submodule.starProjection_inner_eq_zero (fderiv ℝ (fderiv ℝ F) x v w) z hz
  rwa [inner_sub_left, sub_eq_zero] at h

/-- True first variation along the normal displacement. -/
theorem metric_firstVariation_projected (F Z : D → V) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : DifferentiableAt ℝ Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    HasDerivAt (fun t : ℝ => coordinateGram (fun y => F y + t • Z y) x v w)
      (-(2 * inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) (Z x))) 0 := by
  rw [← hessian_pairing_eq_projected F x v w (Z x) hn.self_of_nhds,
    ← mixed_terms_hessian F Z x v w hF hZ hn]
  exact increments_inducedMetric_hasDerivAt F Z x v w (hF.differentiableAt (by norm_num)) hZ

/-- The normal projection is computed from DF at the displayed point. -/
theorem metric_increment_projected (F Z : D → V) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : DifferentiableAt ℝ Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + Z) x v w - coordinateGram F x v w =
      -(2 * inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) (Z x)) + coordinateGram Z x v w := by
  rw [← hessian_pairing_eq_projected F x v w (Z x) hn.self_of_nhds]
  exact metric_increment_hessian F Z x v w hF hZ hn

/-- Evaluate the same finite displacement against the library's binary
symmetric-square second fundamental form on a smooth coordinate map. -/
theorem metric_increment_trueSecondForm (F Z : D → V) (x v w : D)
    (hF : ContDiff ℝ ∞ F) (hZ : DifferentiableAt ℝ Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + Z) x v w - coordinateGram F x v w =
      -(2 * inner ℝ (trueSecondForm (I := 𝓘(ℝ, D)) F hF.contMDiff x
        (symmetricSquareProduct (TangentSpace 𝓘(ℝ, D) x)
          ((tangentSpaceCastModel 𝓘(ℝ, D) x).symm v)
          ((tangentSpaceCastModel 𝓘(ℝ, D) x).symm w)) : V) (Z x)) +
          coordinateGram Z x v w := by
  rw [increments_trueSecondForm_coordinate F hF x v w]
  exact metric_increment_projected F Z x v w (hF.contDiffAt.of_le (by simp)) hZ hn

/-- For a spatially modulated normal field the derivative of the amplitude
disappears from the linear strain. Its terms remain in the quadratic Gram. -/
theorem metric_increment_modulated_normal (F Z : D → V) (a : D → ℝ) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : DifferentiableAt ℝ Z x)
    (ha : DifferentiableAt ℝ a x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + fun y => a y • Z y) x v w - coordinateGram F x v w =
      -(2 * (a x * inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) (Z x))) +
      inner ℝ (a x • fderiv ℝ Z x v + fderiv ℝ a x v • Z x)
              (a x • fderiv ℝ Z x w + fderiv ℝ a x w • Z x) := by
  have hnormal : ∀ᶠ y in 𝓝 x, a y • Z y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy
    exact Submodule.smul_mem _ _ hy
  rw [metric_increment_projected F (fun y => a y • Z y) x v w hF (ha.smul hZ) hnormal,
    coordinateGram_eq, real_inner_smul_right]
  have hj (d : D) : fderiv ℝ (fun y => a y • Z y) x d =
      a x • fderiv ℝ Z x d + fderiv ℝ a x d • Z x := by
    change fderiv ℝ (a • Z) x d = _
    rw [fderiv_smul ha hZ]
    rfl
  rw [hj, hj]


/-- A signed donor with strength C pays its modeled row with coefficient
minus mu² times the donor weight. The true row discrepancy is displayed
explicitly, along with the full physical quadratic term. -/
theorem donor_increment_with_row_error (F U : D → V) (a : D → ℝ) (φ : D →L[ℝ] ℝ)
    (μ C : ℝ) (hC : C ≠ 0) (x v w : D) (hF : ContDiffAt ℝ 2 F x)
    (hU : DifferentiableAt ℝ U x) (ha : DifferentiableAt ℝ a x)
    (hn : ∀ᶠ y in 𝓝 x, U y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    let W := fun y => (μ / (2*C) * a y) • U y
    let row := inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) (U x)
    coordinateGram (F + W) x v w - coordinateGram F x v w =
      -(μ^2 * a x * (φ v * φ w)) - (μ / C * a x) * (row - μ*C * (φ v * φ w))
      + coordinateGram W x v w := by
  dsimp only
  have hn' : ∀ᶠ y in 𝓝 x,
      (μ / (2*C) * a y) • U y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy
    exact Submodule.smul_mem _ _ hy
  rw [metric_increment_projected F (fun y => (μ / (2*C) * a y) • U y) x v w hF
    ((ha.const_mul _).smul hU) hn',
    real_inner_smul_right]
  field_simp
  ring

/-- Sum donor positions before forming the physical Gram. The ordered double
sum retains every pair even when the phases coincide. -/
theorem metric_increment_finite_normal_sum {ι : Type*} (s : Finset ι)
    (F : D → V) (Z : ι → D → V) (x v w : D)
    (hF : ContDiffAt ℝ 2 F x) (hZ : ∀ i ∈ s, DifferentiableAt ℝ (Z i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, Z i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) :
    coordinateGram (F + fun y => ∑ i ∈ s, Z i y) x v w - coordinateGram F x v w =
      -(2 * ∑ i ∈ s, inner ℝ ((LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ F) x v w)) (Z i x)) +
      ∑ i ∈ s, ∑ j ∈ s, inner ℝ (fderiv ℝ (Z i) x v) (fderiv ℝ (Z j) x w) := by
  have hn' : ∀ᶠ y in 𝓝 x, ∑ i ∈ s, Z i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy
    exact Submodule.sum_mem _ hy
  rw [metric_increment_projected _ _ _ _ _ hF (DifferentiableAt.fun_sum hZ) hn',
    coordinateGram_eq, fderiv_fun_sum hZ]
  simp only [sum_apply, sum_inner, inner_sum]
  exact congrArg _ Finset.sum_comm

section Intrinsic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "𝓙" => 𝓘(ℝ, D)

private theorem gram_centered_chart (F : M → V) (x : M)
    (hf : MDifferentiableAt 𝓙 𝓘(ℝ, V) F x) (v w : TangentSpace 𝓙 x) :
    inducedMetric (I := 𝓙) F x v w =
      coordinateGram (F ∘ (extChartAt 𝓙 x).symm) (extChartAt 𝓙 x x)
        (tangentSpaceCastModel 𝓙 x v) (tangentSpaceCastModel 𝓙 x w) := by
  have hdf := hf.mvfderiv
  simp [writtenInExtChartAt] at hdf
  change inner ℝ (mvfderiv 𝓙 F x v) (mvfderiv 𝓙 F x w) = _
  rw [coordinateGram_eq, hdf]
  rfl

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]

/-- Intrinsic identity on the current manifold map, its actual normal bundle
and the original tangent vectors. Only a neighborhood of normality and a C¹
germ of the displacement are needed at the point of evaluation. -/
theorem inducedMetric_increment_trueSecondForm (F Z : M → V) (x : M)
    (hF : ContMDiff 𝓙 𝓘(ℝ, V) ∞ F) (hZ : ContMDiffAt 𝓙 𝓘(ℝ, V) 1 Z x)
    (hn : ∀ᶠ y in 𝓝 x, Z y ∈ normalSpace (I := 𝓙) F y)
    (v w : TangentSpace 𝓙 x) :
    inducedMetric (I := 𝓙) (F + Z) x v w - inducedMetric (I := 𝓙) F x v w =
      -(2 * inner ℝ ((trueSecondForm (I := 𝓙) F hF x
        (symmetricSquareProduct (TangentSpace 𝓙 x) v w) : V)) (Z x)) +
        inducedMetric (I := 𝓙) Z x v w := by
  let e := extChartAt 𝓙 x
  let z := e x
  let Fc := F ∘ e.symm
  let Zc := Z ∘ e.symm
  let vc := tangentSpaceCastModel 𝓙 x v
  let wc := tangentSpaceCastModel 𝓙 x w
  have he : e.symm z = x := extChartAt_to_inv (I := 𝓙) x
  have hfz : ContDiffAt ℝ 2 Fc z := by
    have h := (contMDiffAt_iff.mp ((hF x).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))).2
    simpa [Fc, z, e, contDiffWithinAt_univ] using h
  have hzz : ContDiffAt ℝ 1 Zc z := by
    simpa [Zc, z, e, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hZ).2
  have hcont : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have h : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) :=
      (continuousAt_extChartAt_symm (I := 𝓙) x).tendsto
    rwa [he] at h
  have ht : e.target ∈ 𝓝 z := extChartAt_target_mem_nhds (I := 𝓙) x
  have hnchart : ∀ᶠ y in 𝓝 z, Zc y ∈ (LinearMap.range (fderiv ℝ Fc y).toLinearMap)ᗮ := by
    filter_upwards [hcont.eventually hn, ht] with y hy hyt
    rw [← normalSpace_eq_fixed_chart_range_orthogonal F x y hyt ((hF _).mdifferentiableAt (by simp))]
    exact hy
  have hxz : z ∈ e.target := mem_of_mem_nhds ht
  have hN : normalSpace (I := 𝓙) F x = (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ := by
    have h : normalSpace (I := 𝓙) F (e.symm z) =
        (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ :=
      normalSpace_eq_fixed_chart_range_orthogonal F x z hxz ((hF _).mdifferentiableAt (by simp))
    rwa [he] at h
  have heval : (trueSecondForm (I := 𝓙) F hF x
      (symmetricSquareProduct (TangentSpace 𝓙 x) v w) : V) =
      (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ Fc) z vc wc) := by
    rw [trueSecondForm_product]
    change (normalSpace (I := 𝓙) F x).starProjection _ = _
    rw [hN]
  have hZC : Zc z = Z x := congrArg Z he
  have hG := metric_increment_projected Fc Zc z vc wc hfz
    (hzz.differentiableAt (by norm_num)) hnchart
  rw [hZC, ← heval] at hG
  have hf := (hF x).mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by norm_num)
  rw [gram_centered_chart (F + Z) x (hf.add hz), gram_centered_chart F x hf,
    gram_centered_chart Z x hz]
  exact hG

end Intrinsic

end CriticalEmbedding.Installation.NormalStrain
