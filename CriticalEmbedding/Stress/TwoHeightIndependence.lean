import CriticalEmbedding.Stress.TwoHeightTangents

/-! Independent scalar Riesz tensors in the two geometric cases for a
pair of marks: distinct left lines, or one left line with independent
energy readings. The four energy columns use the original Euclidean basis. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Independent left vectors give independent physically specified Riesz
tensors whenever every energy reading is nonzero. -/
theorem heightRieszColumns_independent_of_left {I : Type*} [Fintype I]
    (l : I → E) (r : I → EuclideanSpace ℝ (Fin 4))
    (hl : LinearIndependent ℝ l) (hr : ∀ i, r i ≠ 0) :
    LinearIndependent ℝ fun i => heightRieszColumns (l i) (r i) := by
  classical
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let ev (j : Fin 4) : PiLp 2 (fun _ : Fin 4 => E) →ₗ[ℝ] E :=
    (LinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Fin 4 → E)).toLinearMap
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have hcoeff (j : Fin 4) : c i * ⟪e j, r i⟫_ℝ = 0 := by
    apply Fintype.linearIndependent_iff.mp hl (fun k => c k * ⟪e j, r k⟫_ℝ) _ i
    have he := congrArg (ev j) hc
    simp only [map_sum, map_smul, map_zero] at he
    calc
      ∑ k, (c k * ⟪e j, r k⟫_ℝ) • l k = ∑ k, c k • ev j (heightRieszColumns (l k) (r k)) :=
        Finset.sum_congr rfl fun k _ => mul_smul _ _ _
      _ = 0 := he
  by_contra hn
  have hzero (j : Fin 4) : ⟪e j, r i⟫_ℝ = 0 := (mul_eq_zero.mp (hcoeff j)).resolve_left hn
  exact hr i <| calc
    r i = ∑ j, ⟪e j, r i⟫_ℝ • e j := (e.sum_repr' _).symm
    _ = 0 := by simp [hzero]

/-- With a fixed nonzero left Riesz vector, the map from energy vectors to
Riesz tensors is injective, so it preserves independence of the readings. -/
theorem heightRieszColumns_independent_of_shared_left {I : Type*}
    (l : E) (hl : l ≠ 0) (r : I → EuclideanSpace ℝ (Fin 4))
    (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ fun i => heightRieszColumns l (r i) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] PiLp 2 (fun _ : Fin 4 => E) :=
    { toFun := heightRieszColumns l
      map_add' := fun x y => by
        ext j
        change ⟪e j, x + y⟫_ℝ • l = ⟪e j, x⟫_ℝ • l + ⟪e j, y⟫_ℝ • l
        rw [inner_add_right, add_smul]
      map_smul' := fun c x => by
        ext j
        change ⟪e j, c • x⟫_ℝ • l = c • ⟪e j, x⟫_ℝ • l
        rw [real_inner_smul_right, mul_smul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz (j : Fin 4) : ⟪e j, x⟫_ℝ = 0 := by
      have he := congrArg (fun v : PiLp 2 (fun _ : Fin 4 => E) => v j) (show T x = 0 from hx)
      exact (smul_eq_zero_iff_left hl).mp he
    calc
      x = ∑ j, ⟪e j, x⟫_ℝ • e j := (e.sum_repr' _).symm
      _ = 0 := by simp [hz]
  exact hr.map' T hker

/-- Distinct left lines supply arbitrary simultaneous scalar heights at the
two marks, with no independence condition on their (nonzero) energy vectors. -/
theorem exists_two_mark_tangent_of_distinct_left (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (l₀ l₁ : E) (h₀ : l₀ ≠ 0) (hline : l₁ ∉ Submodule.span ℝ {l₀})
    (r : Fin 2 → EuclideanSpace ℝ (Fin 4)) (hr : ∀ i, r i ≠ 0)
    (hrank : 3 ≤ Module.finrank ℝ A.range) (d : Fin 2 → ℝ) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0 ∧
      ∀ i, ⟪(![l₀, l₁] : Fin 2 → E) i, H (r i)⟫_ℝ = d i := by
  have hl : LinearIndependent ℝ ![l₀, l₁] := (LinearIndependent.pair_iff' h₀).mpr
    fun c hc => hline (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  exact exists_two_mark_fourColumn_tangent A _ r (heightRieszColumns_independent_of_left _ r hl hr)
    hrank d

/-- At a distinguishing label with one common left line, independence of
the two actual energy directions gives arbitrary joint scalar heights. -/
theorem exists_two_mark_tangent_of_shared_left (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (l : E) (hl : l ≠ 0) (r : Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hr : LinearIndependent ℝ r) (hrank : 3 ≤ Module.finrank ℝ A.range) (d : Fin 2 → ℝ) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0 ∧
      ∀ i, ⟪l, H (r i)⟫_ℝ = d i :=
  exists_two_mark_fourColumn_tangent A (fun _ => l) r
    (heightRieszColumns_independent_of_shared_left l hl r hr) hrank d

#print axioms heightRieszColumns_independent_of_left
#print axioms heightRieszColumns_independent_of_shared_left
#print axioms exists_two_mark_tangent_of_distinct_left
#print axioms exists_two_mark_tangent_of_shared_left

end CriticalEmbedding.Stress
