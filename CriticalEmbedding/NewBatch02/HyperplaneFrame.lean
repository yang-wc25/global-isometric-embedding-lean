import CriticalEmbedding.NewBatch02.OmittedDirections
import CriticalEmbedding.NewBatch02.SmoothHyperplane
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual smooth orthonormal coordinates for a moving hyperplane

The forward coordinate map is the same explicit ambient rotation at every
base point. Its adjoint is a smooth analysis map on the whole ambient space.
Their two products are respectively the identity and the actual orthogonal
projection. No global frame of the moving hyperplanes is assumed.
-/

noncomputable section
open Set Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

open Installation.PulseRotation

variable {r : ℕ}

/-- A fixed orthonormal coordinate system on the fixed omitted hyperplane. -/
def fixedHyperplaneBasis (p : E (r + 1)) (hp : ‖p‖ = 1) :
    OrthonormalBasis (Fin r) ℝ (ℝ ∙ p)ᗮ := by
  letI : Fact (Module.finrank ℝ (E (r + 1)) = r + 1) := ⟨by simp⟩
  exact OrthonormalBasis.fromOrthogonalSpanSingleton r
    (norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero))

/-- Fixed Euclidean coordinates followed by the already proved fiber rotation. -/
def hyperplaneCoordinateIsometry (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) : E r ≃ₗᵢ[ℝ] (ℝ ∙ k)ᗮ :=
  (fixedHyperplaneBasis p hp).repr.symm.trans (hyperplaneRotation p k hp hk ha)

/-- An ambient formula with a fixed domain; no moving-subtype topology occurs here. -/
def hyperplaneSynthesis (p : E (r + 1)) (hp : ‖p‖ = 1) (k : E (r + 1)) :
    E r →L[ℝ] E (r + 1) :=
  (rotation p k).comp ((ℝ ∙ p)ᗮ.subtypeL.comp
    (fixedHyperplaneBasis p hp).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hyperplaneSynthesis_apply (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) (v : E r) :
    hyperplaneSynthesis p hp k v = (hyperplaneCoordinateIsometry p k hp hk ha v : E (r + 1)) := by
  exact (hyperplaneRotation_apply p k hp hk ha ((fixedHyperplaneBasis p hp).repr.symm v)).symm

theorem hyperplaneSynthesis_norm (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) (v : E r) :
    ‖hyperplaneSynthesis p hp k v‖ = ‖v‖ := by
  rw [hyperplaneSynthesis_apply p k hp hk ha]
  exact (hyperplaneCoordinateIsometry p k hp hk ha).norm_map v

theorem hyperplaneSynthesis_inner (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) (u v : E r) :
    inner ℝ (hyperplaneSynthesis p hp k u) (hyperplaneSynthesis p hp k v) = inner ℝ u v := by
  simp only [hyperplaneSynthesis_apply p k hp hk ha]
  exact (hyperplaneCoordinateIsometry p k hp hk ha).inner_map_map u v

theorem hyperplaneSynthesis_range (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) :
    (hyperplaneSynthesis p hp k).range = (ℝ ∙ k)ᗮ := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    change hyperplaneSynthesis p hp k u ∈ (ℝ ∙ k)ᗮ
    rw [hyperplaneSynthesis_apply p k hp hk ha]
    exact (hyperplaneCoordinateIsometry p k hp hk ha u).property
  · intro hv
    refine ⟨(hyperplaneCoordinateIsometry p k hp hk ha).symm ⟨v, hv⟩, ?_⟩
    change hyperplaneSynthesis p hp k
      ((hyperplaneCoordinateIsometry p k hp hk ha).symm ⟨v, hv⟩) = v
    rw [hyperplaneSynthesis_apply p k hp hk ha]
    simp

theorem hyperplaneSynthesis_adjoint_comp_self (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) :
    (hyperplaneSynthesis p hp k).adjoint.comp (hyperplaneSynthesis p hp k) =
      ContinuousLinearMap.id ℝ (E r) := by
  exact (hyperplaneSynthesis p hp k).norm_map_iff_adjoint_comp_self.mp
    (hyperplaneSynthesis_norm p k hp hk ha)

/-- The reverse product is the actual moving orthogonal projection. -/
theorem hyperplaneSynthesis_comp_adjoint (p k : E (r + 1)) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) :
    (hyperplaneSynthesis p hp k).comp (hyperplaneSynthesis p hp k).adjoint =
      (ℝ ∙ k)ᗮ.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hyperplaneSynthesis_range p k hp hk ha]
    exact LinearMap.mem_range_self _ _
  · intro w hw
    rw [← hyperplaneSynthesis_range p k hp hk ha] at hw
    obtain ⟨u, rfl⟩ := hw
    change inner ℝ (v - hyperplaneSynthesis p hp k ((hyperplaneSynthesis p hp k).adjoint v))
      (hyperplaneSynthesis p hp k u) = 0
    rw [inner_sub_left, hyperplaneSynthesis_inner p k hp hk ha,
      ContinuousLinearMap.adjoint_inner_left, sub_self]

section Manifold

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [TopologicalSpace M] [ChartedSpace H M] {s : ℕ∞ω}

theorem contMDiff_hyperplaneSynthesis (p : E (r + 1)) {k : M → E (r + 1)}
    (hp : ‖p‖ = 1) (hk : ∀ x, ‖k x‖ = 1) (ha : ∀ x, k x ≠ -p)
    (hs : ContMDiff I 𝓘(ℝ, E (r + 1)) s k) :
    ContMDiff I 𝓘(ℝ, E r →L[ℝ] E (r + 1)) s (fun x => hyperplaneSynthesis p hp (k x)) := by
  exact (contMDiff_hyperplaneRotation_forward p hp hk ha hs).clm_comp contMDiff_const

theorem contMDiff_hyperplaneAnalysis (p : E (r + 1)) {k : M → E (r + 1)}
    (hp : ‖p‖ = 1) (hk : ∀ x, ‖k x‖ = 1) (ha : ∀ x, k x ≠ -p)
    (hs : ContMDiff I 𝓘(ℝ, E (r + 1)) s k) :
    ContMDiff I 𝓘(ℝ, E (r + 1) →L[ℝ] E r) s
      (fun x => (hyperplaneSynthesis p hp (k x)).adjoint) := by
  let A : (E r →L[ℝ] E (r + 1)) →L[ℝ] (E (r + 1) →L[ℝ] E r) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E r) (F := E (r + 1))).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.contMDiff.comp (contMDiff_hyperplaneSynthesis p hp hk ha hs)

end Manifold

/-- Dimensional avoidance produces one smooth orthonormal coordinate system
on all moving hyperplanes. Analysis is the adjoint of this very same map. -/
theorem exists_smooth_hyperplane_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (k : M → E (r + 1))
    (hk : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ k)
    (hunit : ∀ x, ‖k x‖ = 1) (hdim : n < r) :
    ∃ B : M → (E r →L[ℝ] E (r + 1)),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E r →L[ℝ] E (r + 1)) ∞ B ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1) →L[ℝ] E r) ∞ (fun x => (B x).adjoint) ∧
      (∀ x v, ‖B x v‖ = ‖v‖) ∧
      (∀ x, (B x).range = (ℝ ∙ k x)ᗮ) ∧
      (∀ x, (B x).adjoint.comp (B x) = ContinuousLinearMap.id ℝ (E r)) ∧
      (∀ x, (B x).comp (B x).adjoint = (ℝ ∙ k x)ᗮ.starProjection) := by
  obtain ⟨p, hp, hav⟩ := exists_omitted_antipodes k hk hunit hdim
  exact ⟨fun x => hyperplaneSynthesis p hp (k x),
    contMDiff_hyperplaneSynthesis p hp hunit (fun x => (hav x).2) hk,
    contMDiff_hyperplaneAnalysis p hp hunit (fun x => (hav x).2) hk,
    fun x => hyperplaneSynthesis_norm p (k x) hp (hunit x) (hav x).2,
    fun x => hyperplaneSynthesis_range p (k x) hp (hunit x) (hav x).2,
    fun x => hyperplaneSynthesis_adjoint_comp_self p (k x) hp (hunit x) (hav x).2,
    fun x => hyperplaneSynthesis_comp_adjoint p (k x) hp (hunit x) (hav x).2⟩

#print axioms fixedHyperplaneBasis
#print axioms hyperplaneCoordinateIsometry
#print axioms hyperplaneSynthesis_apply
#print axioms hyperplaneSynthesis_norm
#print axioms hyperplaneSynthesis_inner
#print axioms hyperplaneSynthesis_range
#print axioms hyperplaneSynthesis_adjoint_comp_self
#print axioms hyperplaneSynthesis_comp_adjoint
#print axioms contMDiff_hyperplaneSynthesis
#print axioms contMDiff_hyperplaneAnalysis
#print axioms exists_smooth_hyperplane_coordinates

end CriticalEmbedding.NewBatch02
