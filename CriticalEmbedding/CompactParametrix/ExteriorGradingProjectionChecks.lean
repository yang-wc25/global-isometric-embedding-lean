module

import CriticalEmbedding.CompactParametrix.ExteriorGradingProjection
import CriticalEmbedding.CompactParametrix.ExteriorAdjoint

/-! The vacuum, out-of-range degrees, and the interactions with actual creation and contraction. -/

namespace CriticalEmbedding.CompactParametrix

-- The degree-zero blade in dimension zero is the actual exterior unit.
example :
    exteriorHilbertDegreeProjection 0 0 (exteriorHilbertEquiv 0 1) = exteriorHilbertEquiv 0 1 := by
  rw [exteriorHilbertDegreeProjection_apply_equiv, GradedAlgebra.proj_apply]
  exact congrArg (exteriorHilbertEquiv 0)
    (DirectSum.decompose_of_mem_same (fun r : ℕ ↦ ⋀[ℂ]^r (Fin 0 → ℂ))
      (SetLike.one_mem_graded (fun r : ℕ ↦ ⋀[ℂ]^r (Fin 0 → ℂ))))

-- Vanishing above the dimension is a statement about the canonical algebraic projection.
example {m q : ℕ} (hq : m < q) (x : ExteriorAlgebra ℂ (Fin m → ℂ)) :
    GradedAlgebra.proj (fun r : ℕ ↦ ⋀[ℂ]^r (Fin m → ℂ)) q x = 0 := by
  apply (exteriorHilbertEquiv m).injective
  rw [map_zero, ← exteriorHilbertDegreeProjection_apply_equiv]
  apply PiLp.ext
  intro s
  change exteriorHilbertDegreeProjection m q (exteriorHilbertEquiv m x) s = 0
  have hs : s.card ≤ m := by simpa only [Fintype.card_fin] using s.card_le_univ
  rw [exteriorHilbertDegreeProjection_apply, ite_eq_right (hs.trans_lt hq).ne]

private noncomputable abbrev creation {m : ℕ} (j : Fin m) :=
  exteriorHilbertOperator
    (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ ((Pi.single j (1 : ℂ)) : Fin m → ℂ)))

private noncomputable abbrev contraction {m : ℕ} (j : Fin m) :=
  exteriorHilbertOperator
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j))

private theorem creation_projections {m : ℕ} (q : ℕ) (j : Fin m) :
    (exteriorHilbertDegreeProjection m (q + 1)).comp (creation j) =
        (creation j).comp (exteriorHilbertDegreeProjection m q) ∧
      (exteriorHilbertDegreeProjection m 0).comp (creation j) = 0 := by
  let grades := fun r : ℕ ↦ ⋀[ℂ]^r (Fin m → ℂ)
  let a := ExteriorAlgebra.ι ℂ ((Pi.single j (1 : ℂ)) : Fin m → ℂ)
  have ha : a ∈ grades 1 := by
    simpa only [grades, ExteriorAlgebra.exteriorPower, pow_one] using
      LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ) ((Pi.single j (1 : ℂ)) : Fin m → ℂ)
  constructor
  · apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (exteriorHilbertEquiv m).surjective z
    simp only [ContinuousLinearMap.comp_apply, creation, exteriorHilbertOperator_apply_equiv,
      exteriorHilbertDegreeProjection_apply_equiv, LinearMap.mulLeft_apply]
    apply congrArg (exteriorHilbertEquiv m)
    change GradedAlgebra.proj grades (q + 1) (a * x) = a * GradedAlgebra.proj grades q x
    simp only [GradedAlgebra.proj_apply]
    rw [← Nat.add_comm 1 q]
    exact DirectSum.coe_decompose_mul_add_of_left_mem grades (b := x) (j := q) ha
  · apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (exteriorHilbertEquiv m).surjective z
    have hz : GradedAlgebra.proj grades 0 (a * x) = 0 :=
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le grades (a := a) (b := x) (i := 1) (n := 0)
        ha (by decide)
    simp only [ContinuousLinearMap.comp_apply, zero_apply, creation,
      exteriorHilbertOperator_apply_equiv, exteriorHilbertDegreeProjection_apply_equiv,
      LinearMap.mulLeft_apply]
    exact (congrArg (exteriorHilbertEquiv m) hz).trans (map_zero _)

-- Left wedge by the actual coordinate generator raises degree, with zero degree-zero output.
example {m : ℕ} (q : ℕ) (j : Fin m) :
    (exteriorHilbertDegreeProjection m (q + 1)).comp (creation j) =
        (creation j).comp (exteriorHilbertDegreeProjection m q) ∧
      (exteriorHilbertDegreeProjection m 0).comp (creation j) = 0 :=
  creation_projections q j

-- The genuine Clifford contraction has both degree formulas by taking the Hilbert adjoints.
example {m : ℕ} (q : ℕ) (j : Fin m) :
    (exteriorHilbertDegreeProjection m q).comp (contraction j) =
        (contraction j).comp (exteriorHilbertDegreeProjection m (q + 1)) ∧
      (contraction j).comp (exteriorHilbertDegreeProjection m 0) = 0 := by
  obtain ⟨hs, hz⟩ := creation_projections q j
  let adj (T : ExteriorHilbert m →L[ℂ] ExteriorHilbert m) := T.adjoint
  have hadj : (creation j).adjoint = contraction j := exteriorHilbertOperator_adjoint_creation j
  constructor
  · simpa only [adj, ContinuousLinearMap.adjoint_comp, exteriorHilbertDegreeProjection_adjoint,
      hadj] using congrArg adj hs.symm
  · simpa only [adj, ContinuousLinearMap.adjoint_comp, exteriorHilbertDegreeProjection_adjoint,
      hadj, map_zero] using congrArg adj hz

#print axioms exteriorHilbertDegreeProjection_apply_equiv

end CriticalEmbedding.CompactParametrix
