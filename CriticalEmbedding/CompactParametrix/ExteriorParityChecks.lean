import CriticalEmbedding.CompactParametrix.ExteriorParityTransport
import Mathlib.Tactic.NormNum

/-! Concrete parity families in the published representation and in the full blade Hilbert space. -/

namespace CriticalEmbedding.CompactParametrix

open CriticalEmbedding.SignedPencils.P02

private abbrev evenDegreeZero (m : ℕ) : ExteriorParityDegrees m true :=
  ⟨0, by simp [ExteriorParityDegrees]⟩

private abbrev oddDegreeOne : ExteriorParityDegrees 1 false :=
  ⟨1, by norm_num [ExteriorParityDegrees, Module.finrank_fin_fun]⟩

private abbrev evenDegreeTwo : ExteriorParityDegrees 2 true :=
  ⟨2, by norm_num [ExteriorParityDegrees, Module.finrank_fin_fun]⟩

private noncomputable def singleFamily {m : ℕ} {b : Bool} (q : ExteriorParityDegrees m b)
    (x : ⋀[ℂ]^(q : ℕ) (Fin m → ℂ)) : parityExteriorSpace (Fin m → ℂ) b :=
  Pi.single q x

private theorem include_singleFamily {m : ℕ} {b : Bool} (q : ExteriorParityDegrees m b)
    (x : ⋀[ℂ]^(q : ℕ) (Fin m → ℂ)) :
    exteriorParityInclusion m b (exteriorParityEquiv m b (singleFamily q x)) =
      exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) := by
  classical
  rw [exteriorParityInclusion_apply_equiv, Finset.sum_eq_single q]
  · simp [singleFamily]
  · intro r _ hr
    simp [singleFamily, hr]
  · simp

-- In dimension zero the true degree-zero family supplies the vacuum, fixed by the full action.
example :
    exteriorParityInclusion 0 true (exteriorParityEquiv 0 true
      (parityExteriorAction (Fin 0 → ℂ) true (singleFamily (evenDegreeZero 0)
        (exteriorPower.ιMulti ℂ 0 (fun i : Fin 0 ↦ Fin.elim0 i))))) =
      exteriorHilbertEquiv 0 1 := by
  rw [exteriorParityInclusion_action, include_singleFamily, exteriorHilbertOperator_apply_equiv]
  change exteriorHilbertEquiv 0 (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin 0 → ℂ)))
    (ExteriorAlgebra.ιMulti ℂ 0 (fun i : Fin 0 ↦ Fin.elim0 i))) = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

-- Its original odd representation consists solely of zero.
example (x : parityExteriorSpace (Fin 0 → ℂ) false) : x = 0 := by
  apply (exteriorParityEquiv 0 false).injective
  rw [map_zero]
  apply (WithLp.linearEquiv 2 ℂ ({s : Finset (Fin 0) // decide (Even s.card) = false} → ℂ)).injective
  funext s
  have hempty : s.val = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ Fin.elim0 i
  have h := s.property
  simp [hempty] at h

-- The original odd action negates the actual generator in dimension one.
example (v : Fin 1 → ℂ) :
    exteriorParityInclusion 1 false (exteriorParityEquiv 1 false
      (parityExteriorAction (Fin 1 → ℂ) false (singleFamily oddDegreeOne
        (exteriorPower.ιMulti ℂ 1 (fun _ : Fin 1 ↦ v))))) =
      -exteriorHilbertEquiv 1 (ExteriorAlgebra.ι ℂ v) := by
  rw [exteriorParityInclusion_action, include_singleFamily, exteriorHilbertOperator_apply_equiv]
  change exteriorHilbertEquiv 1 (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin 1 → ℂ)))
    (ExteriorAlgebra.ιMulti ℂ 1 (fun _ : Fin 1 ↦ v))) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply, map_neg, map_neg]

-- One original even family contains independent genuine components in degrees zero and two.
example (x : ⋀[ℂ]^0 (Fin 2 → ℂ)) (y : ⋀[ℂ]^2 (Fin 2 → ℂ)) :
    exteriorParityInclusion 2 true (exteriorParityEquiv 2 true
      (singleFamily (evenDegreeZero 2) x + singleFamily evenDegreeTwo y)) =
      exteriorHilbertEquiv 2 (x : ExteriorAlgebra ℂ (Fin 2 → ℂ)) +
      exteriorHilbertEquiv 2 (y : ExteriorAlgebra ℂ (Fin 2 → ℂ)) := by
  simp only [map_add, include_singleFamily]

-- Transport an arbitrary parity coordinate back to the original representation before its action.
example (m : ℕ) (b : Bool) (v : ExteriorParityHilbert m b) :
    exteriorParityInclusion m b (exteriorParityEquiv m b (parityExteriorAction (Fin m → ℂ) b
      ((exteriorParityEquiv m b).symm v))) =
      exteriorHilbertOperator
        (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap
        (exteriorParityInclusion m b v) := by
  rw [exteriorParityInclusion_action, LinearEquiv.apply_symm_apply]

#print axioms ExteriorParityDegrees
#print axioms ExteriorParityHilbert
#print axioms exteriorParityBladeIndexEquiv
#print axioms exteriorParityEquiv
#print axioms exteriorParityEquiv_apply
#print axioms exteriorParityInclusion
#print axioms exteriorParityInclusion_apply_equiv
#print axioms exteriorParityInclusion_action

end CriticalEmbedding.CompactParametrix
