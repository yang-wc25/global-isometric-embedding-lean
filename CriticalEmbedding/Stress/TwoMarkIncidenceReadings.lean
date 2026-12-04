import CriticalEmbedding.Stress.TwoHeightIndependence
import CriticalEmbedding.Stress.NamedRowDetection

/-! The two marked incidence equations may live on different stress
fibers. Each functional below uses its own marked rows and readings, while
the two functionals act on the same tangent coefficient family. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

variable {I W E : Type*} [Fintype I] [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differential of the scalar incidence equation in the physical
coefficients at a single mark, before restricting to sphere tangents. -/
def scalarIncidenceVariation (row : I → W →ₗ[ℝ] ℝ) (l : E)
    (r : I → EuclideanSpace ℝ (Fin 4)) :
    (I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) where
  toFun H := ∑ i, ⟪l, H i (r i)⟫_ℝ • row i
  map_add' H J := by
    change (∑ i, ⟪l, H i (r i) + J i (r i)⟫_ℝ • row i) = _
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c H := by
    change (∑ i, ⟪l, c • H i (r i)⟫_ℝ • row i) = c • ∑ i, ⟪l, H i (r i)⟫_ℝ • row i
    simp only [real_inner_smul_right, mul_smul, Finset.smul_sum]

theorem scalarIncidenceVariation_apply (row : I → W →ₗ[ℝ] ℝ) (l : E)
    (r : I → EuclideanSpace ℝ (Fin 4)) (H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (w : W) :
    scalarIncidenceVariation row l r H w = ∑ i, row i w * ⟪l, H i (r i)⟫_ℝ := by
  simp [scalarIncidenceVariation, LinearMap.sum_apply, smul_eq_mul, mul_comm]

/-- The product of the tangent hyperplanes of the prescribed energy spheres. -/
def sphereCoefficientTangents (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :
    Submodule ℝ (I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :=
  Submodule.pi Set.univ fun i => (coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i)).ker

variable {W₀ W₁ : Type*} [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₁] [Module ℝ W₁]

/-- Distinct left lines give joint surjectivity onto the two actual dual
stress fibers, even when these two stress spaces are different. -/
theorem distinct_left_incidence_surjective
    (row₀ : I → W₀ →ₗ[ℝ] ℝ) (row₁ : I → W₁ →ₗ[ℝ] ℝ)
    (h₀ : ∀ w, (∀ i, row₀ i w = 0) → w = 0) (h₁ : ∀ w, (∀ i, row₁ i w = 0) → w = 0)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (l₀ l₁ : E) (hl : l₀ ≠ 0)
    (hdist : l₁ ∉ Submodule.span ℝ {l₀}) (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hr : ∀ i j, r i j ≠ 0) (hrank : ∀ i, 3 ≤ Module.finrank ℝ (A i).range) :
    Function.Surjective (((scalarIncidenceVariation row₀ l₀ fun i => r i 0).prod
      (scalarIncidenceVariation row₁ l₁ fun i => r i 1)).domRestrict (sphereCoefficientTangents A)) := by
  classical
  rintro ⟨T₀, T₁⟩
  obtain ⟨d₀, hd₀⟩ := exists_tensor_sum_of_detects row₀ h₀ T₀
  obtain ⟨d₁, hd₁⟩ := exists_tensor_sum_of_detects row₁ h₁ T₁
  choose H htan hval using fun i => exists_two_mark_tangent_of_distinct_left (A i) l₀ l₁ hl hdist
    (r i) (hr i) (hrank i) ![d₀ i, d₁ i]
  have hfirst (i : I) : ⟪l₀, H i (r i 0)⟫_ℝ = d₀ i := hval i 0
  have hsecond (i : I) : ⟪l₁, H i (r i 1)⟫_ℝ = d₁ i := hval i 1
  refine ⟨⟨H, fun i _ => htan i⟩, Prod.ext ?_ ?_⟩
  · change scalarIncidenceVariation row₀ l₀ (fun i => r i 0) H = T₀
    ext w
    rw [scalarIncidenceVariation_apply]
    simpa only [hfirst, smul_eq_mul] using hd₀ w
  · change scalarIncidenceVariation row₁ l₁ (fun i => r i 1) H = T₁
    ext w
    rw [scalarIncidenceVariation_apply]
    simpa only [hsecond, smul_eq_mul] using hd₁ w

/-- Named-list Gram floors imply detection on each mark whenever lists of
the stipulated size exist. This can be used on distinct fibers separately. -/
theorem detects_of_named_row_floor {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [DecidableEq I] (t : I → U →ₗ[ℝ] ℝ) (k : ℕ) (hk : k ≤ Fintype.card I)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ s : Finset I, s.card = k → ∀ u,
      κ * ‖u‖ ^ 2 ≤ ∑ i ∈ s, (t i u) ^ 2) :
    ∀ u, (∀ i, t i u = 0) → u = 0 := by
  intro u hu
  by_contra hn
  exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr hn) 2)))
    (by simpa [hu] using full_row_floor_of_named_lists t k hk κ h u)

/-- For a shared left line, scalar weights supported on the distinguishing
labels give a vertical change in the second equation while fixing the
whole first equation. -/
theorem exists_shared_left_vertical_incidence
    (row₀ : I → W₀ →ₗ[ℝ] ℝ) (row₁ : I → W₁ →ₗ[ℝ] ℝ)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (l : E) (hl : l ≠ 0)
    (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4)) (s : Finset I)
    (hr : ∀ i ∈ s, LinearIndependent ℝ (r i)) (hrank : ∀ i ∈ s, 3 ≤ Module.finrank ℝ (A i).range)
    (d : I → ℝ) (hsupp : ∀ i, i ∉ s → d i = 0) :
    ∃ H ∈ sphereCoefficientTangents A,
      scalarIncidenceVariation row₀ l (fun i => r i 0) H = 0 ∧
      scalarIncidenceVariation row₁ l (fun i => r i 1) H = ∑ i, d i • row₁ i := by
  classical
  have vary (i : I) : ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) H = 0 ∧
      ⟪l, H (r i 0)⟫_ℝ = 0 ∧ ⟪l, H (r i 1)⟫_ℝ = d i := by
    by_cases hi : i ∈ s
    · obtain ⟨H, ht, hv⟩ := exists_two_mark_tangent_of_shared_left (A i) l hl (r i)
        (hr i hi) (hrank i hi) ![0, d i]
      exact ⟨H, ht, hv 0, hv 1⟩
    · exact ⟨0, by simp, by simp, by simp [hsupp i hi]⟩
  choose H htan hfirst hsecond using vary
  refine ⟨H, fun i _ => htan i, ?_, ?_⟩
  · change (∑ i, ⟪l, H i (r i 0)⟫_ℝ • row₀ i) = 0
    simp [hfirst]
  · change (∑ i, ⟪l, H i (r i 1)⟫_ℝ • row₁ i) = _
    simp only [hsecond]

#print axioms scalarIncidenceVariation_apply
#print axioms distinct_left_incidence_surjective
#print axioms detects_of_named_row_floor
#print axioms exists_shared_left_vertical_incidence

end CriticalEmbedding.Stress
