import CriticalEmbedding.NewBatch02.HyperplaneFrame

/-!
# Cancellation of two orthonormal columns in one trivial ambient space

Eliminate the first column, express the second column in the resulting fixed
Euclidean space, then eliminate that very column. The adjoint of the composite
synthesis map recovers coordinates on the common orthogonal complement.
-/

noncomputable section
open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Coordinates in the common orthogonal complement of two actual columns. -/
structure TwoColumnCoordinates (r : ℕ) {a : ℕ} (k₁ k₂ : M → E a) where
  synthesis : M → E r →L[ℝ] E a
  smooth_synthesis :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E r →L[ℝ] E a) ∞ synthesis
  smooth_analysis :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a →L[ℝ] E r) ∞ (fun x ↦ (synthesis x).adjoint)
  norm_synthesis : ∀ x v, ‖synthesis x v‖ = ‖v‖
  range_synthesis : ∀ x, (synthesis x).range = (ℝ ∙ k₁ x)ᗮ ⊓ (ℝ ∙ k₂ x)ᗮ
  analysis_synthesis : ∀ x, (synthesis x).adjoint.comp (synthesis x) =
    ContinuousLinearMap.id ℝ (E r)
  synthesis_analysis : ∀ x, (synthesis x).comp (synthesis x).adjoint =
    ((ℝ ∙ k₁ x)ᗮ ⊓ (ℝ ∙ k₂ x)ᗮ).starProjection

private theorem range_two_column_comp
    (A : E (r + 1) →L[ℝ] E (r + 2)) (B : E r →L[ℝ] E (r + 1))
    (u v : E (r + 2)) (hA : A.range = (ℝ ∙ u)ᗮ)
    (hB : B.range = (ℝ ∙ A.adjoint v)ᗮ) :
    (A.comp B).range = (ℝ ∙ u)ᗮ ⊓ (ℝ ∙ v)ᗮ := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨hA ▸ LinearMap.mem_range_self A.toLinearMap (B z), ?_⟩
    have hz : B z ∈ (ℝ ∙ A.adjoint v)ᗮ := hB ▸ LinearMap.mem_range_self B.toLinearMap z
    change A (B z) ∈ (ℝ ∙ v)ᗮ
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← A.adjoint_inner_left (B z) v]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
  · rintro ⟨hu, hv⟩
    obtain ⟨y, rfl⟩ := hA.symm ▸ hu
    have hy : y ∈ B.range := by
      rw [hB, Submodule.mem_orthogonal_singleton_iff_inner_right, A.adjoint_inner_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩

/-- The product of an isometric synthesis and its adjoint is the orthogonal
projection onto its range, here the specified common complement. -/
private theorem synthesis_comp_adjoint_eq_projection
    (C : E r →L[ℝ] E (r + 2)) (K : Submodule ℝ (E (r + 2)))
    (hK : C.range = K) (hc : ∀ v, ‖C v‖ = ‖v‖) :
    C.comp C.adjoint = K.starProjection := by
  have hi := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) C).mp hc
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hK]
    exact LinearMap.mem_range_self C.toLinearMap _
  · intro w hw
    rw [← hK] at hw
    obtain ⟨u, rfl⟩ := hw
    change inner ℝ (v - C (C.adjoint v)) (C u) = 0
    rw [inner_sub_left, hi, C.adjoint_inner_left, sub_self]

/-- For a compact source of dimension strictly below the final dimension,
two unit orthogonal columns determine smooth Euclidean coordinates on their
common complement. The chosen poles may differ between the two reductions. -/
theorem exists_smooth_two_column_coordinates [CompactSpace M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (k₁ k₂ : M → E (r + 2))
    (hs₁ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 2)) ∞ k₁)
    (hs₂ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 2)) ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0) (hd : n < r) :
    Nonempty (TwoColumnCoordinates (n := n) r k₁ k₂) := by
  obtain ⟨A, hsA, hsA', hnA, hrA, _, hprojA⟩ :=
    exists_smooth_hyperplane_coordinates (n := n) (M := M) (r := r + 1) k₁ hs₁ hu₁
      (Nat.lt_trans hd (Nat.lt_succ_self r))
  let w (x : M) := (A x).adjoint (k₂ x)
  have hw : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ w := hsA'.clm_apply hs₂
  have hwunit (x : M) : ‖w x‖ = 1 := by
    have hx : k₂ x ∈ (ℝ ∙ k₁ x)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth x)
    calc
      ‖w x‖ = ‖A x (w x)‖ := (hnA x _).symm
      _ = ‖((A x).comp (A x).adjoint) (k₂ x)‖ := rfl
      _ = 1 := by rw [hprojA x, Submodule.starProjection_eq_self_iff.mpr hx, hu₂ x]
  obtain ⟨B, hsB, hsB', hnB, hrB, _, _⟩ := exists_smooth_hyperplane_coordinates (n := n) (M := M) (r := r) w hw hwunit hd
  let C (x : M) := (A x).comp (B x)
  have hnorm (x : M) (v : E r) : ‖C x v‖ = ‖v‖ := (hnA x _).trans (hnB x _)
  have hrange (x : M) : (C x).range = (ℝ ∙ k₁ x)ᗮ ⊓ (ℝ ∙ k₂ x)ᗮ :=
    range_two_column_comp (A x) (B x) (k₁ x) (k₂ x) (hrA x) (hrB x)
  refine ⟨⟨C, hsA.clm_comp hsB, ?_, hnorm, hrange, ?_, ?_⟩⟩
  · simpa only [C, ContinuousLinearMap.adjoint_comp] using hsB'.clm_comp hsA'
  · exact fun x ↦ (C x).norm_map_iff_adjoint_comp_self.mp (hnorm x)
  · exact fun x ↦ synthesis_comp_adjoint_eq_projection (C x) _ (hrange x) (hnorm x)

/-- The literal reverse analysis and synthesis recover each vector of the
original common complement in its original ambient space. -/
theorem TwoColumnCoordinates.reconstruct {a : ℕ} {k₁ k₂ : M → E a}
    (c : TwoColumnCoordinates (n := n) r k₁ k₂) (x : M) (v : E a)
    (hv₁ : inner ℝ (k₁ x) v = 0) (hv₂ : inner ℝ (k₂ x) v = 0) :
    c.synthesis x ((c.synthesis x).adjoint v) = v := by
  change ((c.synthesis x).comp (c.synthesis x).adjoint) v = v
  rw [c.synthesis_analysis]
  exact Submodule.starProjection_eq_self_iff.mpr
    ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv₁,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv₂⟩

/-- The dimensions of the two cancellations in the manuscript, with the
columns in the original stabilised ambient space. -/
theorem exists_critical_two_column_coordinates [CompactSpace M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 2 ≤ n) (k₁ k₂ : M → E (2 * n + 1))
    (hs₁ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n + 1)) ∞ k₁)
    (hs₂ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n + 1)) ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0) :
    Nonempty (TwoColumnCoordinates (n := n) (2 * n - 1) k₁ k₂) := by
  revert k₁ k₂
  rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega]
  exact fun k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth ↦
    exists_smooth_two_column_coordinates k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth (by omega)

#print axioms exists_critical_two_column_coordinates
#print axioms exists_smooth_two_column_coordinates
#print axioms TwoColumnCoordinates.reconstruct

end CriticalEmbedding.NewBatch02
