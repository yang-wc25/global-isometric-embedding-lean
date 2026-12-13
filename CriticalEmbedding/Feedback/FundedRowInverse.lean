import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold

noncomputable section
open Set Function Filter Manifold IsManifold Matrix MeasureTheory Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalSampledShape
open CriticalEmbedding.NewBatch09 GlobalEmbedding.NormalPolar

section FundedInverse
open Function GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Correction.IntegerCarriers
open scoped InnerProductSpace ComplexOrder MatrixOrder
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {n k : ℕ}

/-- The physical sample already rules out a singular row. For such a
row the generalized inverse is zero and the second table vanishes. -/
theorem funded_sample_onto
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {C : S →L[ℝ] CriticalEmbedding.E k}
    {jet : CriticalEmbedding.E n →L[ℝ] S →L[ℝ] CriticalEmbedding.E k}
    {ξ : StrongDual ℝ (CriticalEmbedding.E n)} {b : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)}
    {Q : Fin 2 → S} {H : Matrix (Fin n) (Fin n) ℂ}
    (physical : NativePhysicalSampleAt j metric e C jet ξ b Q H) : Surjective C := by
  by_contra bad
  have no : ¬ (metricRowGram metric C).IsInvertible := by
    intro inv
    apply bad
    intro y
    exact ⟨metricRowRightInverse metric C y,inv.self_apply_inverse y⟩
  have zero : metricRowRightInverse metric C = 0 := by
    unfold metricRowRightInverse
    rw [ContinuousLinearMap.inverse_of_not_isInvertible no]
    simp
  let tab (i : Fin 2) := (fullShapeJetTable j metric e (C,jet) ξ (b i) Q).2
  have vanish (i : Fin 2) : tab i = 0 := by
    funext u v
    change mixedStressCovector j ξ (b i) (metricRowRightInverse metric C (jet (e u) (Q v))) = 0
    rw [zero,ContinuousLinearMap.zero_apply,map_zero]
  let T := nativePhysicalPair j metric e C jet ξ b Q
  have second : T.2 = 0 := by
    change columnsOfRealImag
      (Fintype.linearCombination ℝ tab (Pi.single 0 1))
      (Fintype.linearCombination ℝ tab (Pi.single 1 1)) = 0
    simp only [Fintype.linearCombination_apply_single,one_smul,vanish] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
  have empty : phaseRowGram T.1 T.2 = 0 := by rw [second]; simp [phaseRowGram]
  rw [empty] at gram
  exact (lt_irrefl (0 : ℂ)) (gram.diag_pos (i:=0))

/-- A rank-one perturbation with zero component in direction u tests
the full surjectivity radius, including its scale. -/
theorem funded_row_price_of_ball (C : S →L[ℝ] CriticalEmbedding.E k)
    {a : ℝ} (hp : 0 < a)
    (ball : ∀ F : S →L[ℝ] CriticalEmbedding.E k, ‖F-C‖ ≤ a → Surjective F) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv C‖ ≤ a⁻¹ := by
  have onto := ball C (by simpa using hp.le)
  apply mixed_carrier_riesz_row_inverse_norm_le C onto hp
  intro u
  by_cases hz : u = 0
  · simp [hz]
  have hu := norm_pos_iff.mpr hz
  by_contra! small
  let R := (InnerProductSpace.toDual ℝ S (C.adjoint u)).smulRight ((‖u‖^2)⁻¹ • u)
  have price : ‖R‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    intro x
    change ‖inner ℝ (C.adjoint u) x • ((‖u‖^2)⁻¹ • u)‖ ≤ a * ‖x‖
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖u‖^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜:=ℝ) (C.adjoint u) x).trans
      (mul_le_mul_of_nonneg_right small.le (norm_nonneg x))) (by positivity)).trans_eq ?_
    field_simp <;> ring
  have near : ‖(C-R)-C‖ ≤ a := by
    rw [show (C-R)-C = -R by abel,norm_neg]
    exact price
  obtain ⟨x,hx⟩ := ball (C-R) near u
  have cancel : inner ℝ u ((C-R) x) = 0 := by
    change inner ℝ u (C x - inner ℝ (C.adjoint u) x • ((‖u‖^2)⁻¹ • u)) = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,C.adjoint_inner_left]
    field_simp <;> ring
  rw [hx] at cancel
  exact hz ((inner_self_eq_zero (𝕜:=ℝ)).mp cancel)

/-- The change of output basis at the observed point is an isometry.
Only the nominal ball and the verified distance to its center are used. -/
theorem funded_row_price_of_named (C : S →L[ℝ] CriticalEmbedding.E k)
    {T M₀ : S →L[ℝ] CriticalEmbedding.E k} {a : ℝ} (hp : 0 < a)
    (close : ‖T-M₀‖ ≤ a)
    (robust : ∀ F : S →L[ℝ] CriticalEmbedding.E k, ‖F-M₀‖ ≤ 2*a → Surjective F)
    (rot : ∃ U : CriticalEmbedding.E k ≃ₗᵢ[ℝ] CriticalEmbedding.E k, ∀ v, C v = U (T v)) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv C‖ ≤ a⁻¹ := by
  obtain ⟨U,applyU⟩ := rot
  apply funded_row_price_of_ball C hp
  intro F near
  let G := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp F
  have offset : ‖G-T‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    intro v
    have eq : U ((G-T) v) = (F-C) v := by
      change U (U.symm (F v) - T v) = F v - C v
      rw [map_sub,U.apply_symm_apply,applyU]
    rw [← U.norm_map ((G-T) v),eq]
    exact ((F-C).le_opNorm v).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  have hit : ‖G-M₀‖ ≤ 2*a := by
    rw [two_mul]
    rw [show G-M₀ = (G-T)+(T-M₀) by abel]
    exact (norm_add_le _ _).trans (add_le_add offset close)
  intro y
  obtain ⟨x,hx⟩ := robust G hit (U.symm y)
  exact ⟨x,U.symm.injective hx⟩

/-- A nominal kernel vector normalized in the prescribed stress energy.
The dimension hypothesis is already part of the installation receipt. -/
theorem funded_nominal_unit (C : S →L[ℝ] CriticalEmbedding.E k)
    (gap : k < Module.finrank ℝ S) (energy : S → ℝ)
    (pos : ∀ v : S, v ≠ 0 → 0 < energy v)
    (scale : ∀ (v : S) (r : ℝ), energy (r • v) = r*r*energy v) :
    ∃ v : S, energy v = 1 ∧ C v = 0 := by
  let L := C.toLinearMap
  have rank := L.finrank_range_add_finrank_ker
  have small := Submodule.finrank_le L.range
  change Module.finrank ℝ L.range ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) at small
  rw [finrank_euclideanSpace_fin] at small
  have hk : 0 < Module.finrank ℝ L.ker := by omega
  obtain ⟨u,hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℝ) (M:=L.ker)).mp hk
  have en := pos (u:S) (fun h ↦ hu (Subtype.ext h))
  have nz := (Real.sqrt_pos.mpr en).ne'
  refine ⟨(Real.sqrt (energy (u:S)))⁻¹ • (u:S),?_,L.ker.smul_mem _ u.property⟩
  rw [scale]
  calc
    _ = ((Real.sqrt (energy (u:S)))⁻¹)^2 * (Real.sqrt (energy (u:S)))^2 := by
      rw [pow_two ((Real.sqrt (energy (u:S)))⁻¹),Real.sq_sqrt en.le]
    _ = 1 := by rw [← mul_pow,inv_mul_cancel₀ nz,one_pow]

#print axioms funded_sample_onto
#print axioms funded_row_price_of_named
#print axioms funded_nominal_unit
end FundedInverse

end CriticalEmbedding.Endpoint
end
