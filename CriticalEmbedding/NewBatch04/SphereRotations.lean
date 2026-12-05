module

public import CriticalEmbedding.NewBatch04.SphereMonomialMoments
public import Mathlib.Analysis.Complex.Isometry

/-! Preservation of the normalized complex sphere measure by coordinatewise rotations. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped Pointwise

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

def coordinateRotation (t : Fin m → Circle) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i => rotation (t i))

@[simp] theorem coordinateRotation_apply (t : Fin m → Circle)
    (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    coordinateRotation t x i = (t i : ℂ) * x i := rfl

def sphereRotation (t : Fin m → Circle) : ComplexUnitSphere m ≃ₜ ComplexUnitSphere m :=
  (coordinateRotation t).toHomeomorph.subtype fun x => by
    change x ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↔
      coordinateRotation t x ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

@[simp] theorem sphereRotation_apply_val (t : Fin m → Circle) (u : ComplexUnitSphere m) :
    (sphereRotation t u).val = coordinateRotation t u.val := rfl

theorem coordinateRotation_measurePreserving (t : Fin m → Circle) :
    MeasurePreserving (coordinateRotation t) (complexAmbientHaar m) (complexAmbientHaar m) := by
  rw [Measure.isAddLeftInvariant_eq_smul (complexAmbientHaar m)
    (volume : Measure (EuclideanSpace ℂ (Fin m)))]
  exact (coordinateRotation t).measurePreserving.smul_measure _

/-- The ambient preimage of the open radial cone agrees with the cone over the sphere preimage. -/
private theorem sphereRotation_cone_preimage (t : Fin m → Circle) (A : Set (ComplexUnitSphere m)) :
    (coordinateRotation t) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereRotation t) ⁻¹' A)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨(sphereRotation t).symm u, ?_, rfl⟩, ?_⟩
    · change (sphereRotation t) ((sphereRotation t).symm u) ∈ A
      simpa only [Homeomorph.apply_symm_apply] using hu
    · apply (coordinateRotation t).injective
      rw [map_smul]
      change r • ((sphereRotation t) ((sphereRotation t).symm u)).val = coordinateRotation t x
      rwa [Homeomorph.apply_symm_apply]
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨r, hr, _, ⟨sphereRotation t u, hu, rfl⟩, ?_⟩
    exact ((coordinateRotation t).map_smul r u.val).symm

/-- The coordinate rotations preserve precisely the M2 probability on the unit sphere. -/
theorem sphereRotation_measurePreserving (hm : 0 < m) (t : Fin m → Circle) :
    MeasurePreserving (sphereRotation t) (complexSphereProbability hm) (complexSphereProbability hm) := by
  have hsurf : MeasurePreserving (sphereRotation t)
      (complexAmbientHaar m).toSphere (complexAmbientHaar m).toSphere := by
    refine ⟨(sphereRotation t).measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (sphereRotation t).measurable hA,
      Measure.toSphere_apply' _ ((sphereRotation t).measurable hA), Measure.toSphere_apply' _ hA,
      ← sphereRotation_cone_preimage t A,
      (coordinateRotation_measurePreserving t).measure_preimage_emb
        (coordinateRotation t).toHomeomorph.measurableEmbedding]
  exact hsurf.smul_measure _

end CriticalEmbedding.NewBatch04
