import CriticalEmbedding.Installation.NativeTangentialFactor
noncomputable section
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeTangentialFactor
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Two mutually perpendicular isometric line inclusions in a plane tilt
the normal space. The old nonzero tangent really leaks. -/
example (A W : D →ₗᵢ[ℝ] V) (hperp : ∀ x, W x ∈ firstJetNormal A.toContinuousLinearMap)
    (μ : ℝ) (hm : μ ≠ 0) (u : D) (hu : u ≠ 0) :
    let B := A.toContinuousLinearMap + μ • W.toContinuousLinearMap
    (firstJetNormal B).starProjection (A u) ≠ 0 ∧
      (firstJetNormal B).starProjection (A u) = (-μ) • tiltOperator A.toContinuousLinearMap W.toContinuousLinearMap μ (A u) := by
  intro B
  let T := LinearMap.range A.toContinuousLinearMap.toLinearMap
  let N := firstJetNormal A.toContinuousLinearMap
  have hold (x : D) : N.starProjection (A x) = 0 := by
    have hmem : A x ∈ T := ⟨x,rfl⟩
    change Tᗮ.starProjection (A x) = 0
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hmem,sub_self]
  have huT : A u ∈ T := ⟨u,rfl⟩
  constructor
  · intro hz
    rw [Submodule.starProjection_orthogonal_val,sub_eq_zero] at hz
    have hmem := Submodule.starProjection_apply_mem (LinearMap.range B.toLinearMap) (A u)
    rw [← hz] at hmem
    obtain ⟨x,hx⟩ := hmem
    change A x + μ • W x = A u at hx
    have h := congrArg (fun z => N.starProjection z) hx
    have hfix : N.starProjection (W x) = W x := Submodule.starProjection_eq_self_iff.mpr (hperp x)
    simp only [map_add,map_smul,hold,zero_add,hfix] at h
    have hw := (smul_eq_zero.mp h).resolve_left hm
    have hx0 := W.injective (hw.trans W.map_zero.symm)
    have hau : A u = 0 := by simpa [hx0] using hx.symm
    exact hu (A.injective (hau.trans A.map_zero.symm))
  · have h := normal_of_old_tangent A.toContinuousLinearMap W.toContinuousLinearMap μ (A u) A.injective
    rwa [Submodule.starProjection_eq_self_iff.mpr huT] at h

#print axioms CriticalEmbedding.Installation.NativeTangentialFactor.tangentCoordinates
#print axioms CriticalEmbedding.Installation.NativeTangentialFactor.tiltOperator
#print axioms CriticalEmbedding.Installation.NativeTangentialFactor.normal_of_old_tangent
#print axioms CriticalEmbedding.Installation.NativeTangentialFactor.exists_tilt_operator_jets
