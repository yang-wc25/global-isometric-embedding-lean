import CriticalEmbedding.Feedback.MovingTaylorRemainder
import CriticalEmbedding.Endpoint.MeanModeAssembly

/-!
# The signed first variation of a material kernel symbol

Rescale only the actual center-to-observer segment. The expansion
retains the derivative of the live projection. This gives the signed
row term with the same right inverse at the same center. No global
smooth extension of any coefficient is required.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev movingOffsetMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingOffsetMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingOffsetMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] movingOffsetMapNorm movingOffsetMapSeminorm movingOffsetMapSpace

private abbrev movingOffsetMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingOffsetMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := movingOffsetMapNorm A B
  infer_instance

attribute [local instance 2300] movingOffsetMapOpNorm movingOffsetMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

/-- After dividing by the flight length, order p+1 in the original
Taylor error has size (d/t)^p in the actual offset variable. -/
theorem moving_offset_remainder_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Model → V} {O : Set Model} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O)
    (J p : ℕ) (z v : Model) (t d : Pos) (fit : (d:ℝ) ≤ t) (C : ℝ) (hC : 0 ≤ C) :
    let path := segment ℝ z (z+(d:ℝ) • v)
    path ⊆ O →
    (∀ k, 1 ≤ k → k ≤ max J (p+1) → ∀ y ∈ path,
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f y‖ ≤ C) →
    ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun w ↦
      (d:ℝ)⁻¹ • (f (z+(d:ℝ) • w) - frechetTaylor f p z ((d:ℝ) • w))) v‖ ≤
      C*((d:ℝ)/t)^p*(max 1 ‖v‖)^(p+1) := by
  intro path inside paid k hk
  let x := z+(d:ℝ) • v
  let err := fun y ↦ f y - frechetTaylor f p z (y-z)
  let divided := (d:ℝ)⁻¹ • err
  have jet := moving_taylor_remainder_jet op smooth J p z v t d d le_rfl fit C hC inside paid
  have regular : ContDiffAt ℝ k err x :=
    (jet.smooth.contDiffAt (op.mem_nhds (inside (right_mem_segment ℝ z x)))).of_le (by simp)
  have read : (fun w ↦ (d:ℝ)⁻¹ •
      (f (z+(d:ℝ) • w) - frechetTaylor f p z ((d:ℝ) • w))) =
      fun w ↦ divided (z+(d:ℝ) • w) := by
    funext w
    simp only [divided,Pi.smul_apply,err,add_sub_cancel_left]
  have scaling := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling divided z
    (inv_ne_zero d.property.ne') k v
  simp only [inv_inv] at scaling
  rw [read,scaling,norm_smul,Real.norm_of_nonneg (pow_nonneg d.property.le _)]
  change (d:ℝ)^k*‖iteratedFDeriv ℝ k ((d:ℝ)⁻¹ • err) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply regular,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr d.property.le),mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (jet.budget.2.2 k hk x (mem_singleton _))
    (inv_nonneg.mpr d.property.le)).trans_eq
  rw [pow_succ ((d:ℝ)/t)]
  field_simp [t.property.ne',d.property.ne'] <;> ring

private theorem moving_linear_polynomial (f : Model → ℝ) (z w : Model) (d : ℝ) :
    frechetTaylor f 1 z (d • w) = f z + d*fderiv ℝ f z w := by
  unfold frechetTaylor
  rw [Finset.sum_range_succ]
  simp [iteratedFDeriv_one_apply]

/-- On a center kernel vector the live velocity is the negative
right-inverse reading of the row derivative. The displayed sum
therefore cancels that entire first variation, at all offset orders. -/
theorem moving_offset_symbol_jet
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ u : S, u ≠ 0 → 0 < met u u)
    (row : Model → S →L[ℝ] Column) {O : Set Model} (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ row O) (onto : ∀ x ∈ O, Surjective (row x))
    (J : ℕ) (z v : Model) (t d : Pos) (fit : (d:ℝ) ≤ t)
    (C : ℝ) (hC : 0 ≤ C) :
    let path := segment ℝ z (z+(d:ℝ) • v)
    let P := fun y ↦ metricKernelProjection met (row y)
    path ⊆ O →
    (∀ k, 1 ≤ k → k ≤ max J 2 → ∀ y ∈ path,
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k P y‖ ≤ C) →
    ∀ (read : StrongDual ℝ S) (Q : S), Q ∈ (row z).ker →
    ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun w ↦
      (d:ℝ)⁻¹*(read (P (z+(d:ℝ) • w) Q) - read Q) +
        metricRowCoefficient met (row z) read (fderiv ℝ row z w Q)) v‖ ≤
      ‖read‖*‖Q‖*C*((d:ℝ)/t)*(max 1 ‖v‖)^2 := by
  intro path P inside paid read Q kernel k hk
  let test : (S →L[ℝ] S) →L[ℝ] ℝ := read.comp (ContinuousLinearMap.apply ℝ S Q)
  let f := test ∘ P
  have hz : z ∈ O := inside (left_mem_segment ℝ z _)
  have regular : ContDiffOn ℝ ∞ P O :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const smooth
      (fun _ _ ↦ positive) onto
  have smoothf : ContDiffOn ℝ ∞ f O := test.contDiff.comp_contDiffOn regular
  have testBound : ‖test‖ ≤ ‖read‖*‖Q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro L
    change ‖read (L Q)‖ ≤ _
    rw [mul_right_comm ‖read‖ ‖Q‖ ‖L‖,mul_assoc]
    exact (read.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  have scalar (l : ℕ) (hl : 1 ≤ l) (high : l ≤ max J 2) (y : Model) (hy : y ∈ path) :
      (t:ℝ)^(l-1)*‖iteratedFDeriv ℝ l f y‖ ≤ ‖read‖*‖Q‖*C := by
    have reg : ContDiffAt ℝ l P y :=
      (regular.contDiffAt (op.mem_nhds (inside hy))).of_le (by simp)
    change (t:ℝ)^(l-1)*‖iteratedFDeriv ℝ l (test ∘ P) y‖ ≤ _
    rw [test.iteratedFDeriv_comp_left reg le_rfl]
    apply (mul_le_mul_of_nonneg_left (test.norm_compContinuousMultilinearMap_le _)
      (pow_nonneg t.property.le _)).trans
    rw [mul_left_comm]
    exact mul_le_mul testBound (paid l hl high y hy)
      (mul_nonneg (pow_nonneg t.property.le _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have centre : f z = read Q := by
    change read (metricKernelProjection met (row z) Q) = read Q
    rw [metricKernelProjection_of_mem _ _ _ kernel]
  have first (w : Model) :
      fderiv ℝ f z w = -metricRowCoefficient met (row z) read (fderiv ℝ row z w Q) := by
    have chain := test.hasFDerivAt.comp z
      ((regular.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (test ∘ P) z w = _
    rw [chain.fderiv]
    change read (fderiv ℝ P z w Q) = _
    have same : fderiv ℝ P z w Q =
        -metricRowRightInverse met (row z) (fderiv ℝ row z w Q) :=
      fderiv_metricKernelProjection_apply_of_mem op (fun _ ↦ met) row
        contDiffOn_const (smooth.of_le (by simp)) (fun _ _ ↦ positive) onto hz w Q kernel
    rw [same,map_neg]
    rfl
  have eqn : (fun w ↦ (d:ℝ)⁻¹*(read (P (z+(d:ℝ) • w) Q) - read Q) +
        metricRowCoefficient met (row z) read (fderiv ℝ row z w Q)) =
      fun w ↦ (d:ℝ)⁻¹ • (f (z+(d:ℝ) • w) - frechetTaylor f 1 z ((d:ℝ) • w)) := by
    funext w
    change (d:ℝ)⁻¹*(f (z+(d:ℝ) • w) - read Q) + _ = _
    rw [moving_linear_polynomial,centre,first,smul_eq_mul]
    field_simp [d.property.ne'] <;> ring
  rw [eqn]
  simpa only [pow_one] using moving_offset_remainder_jet op smoothf J 1 z v t d fit
    (‖read‖*‖Q‖*C) (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC)
    inside scalar k hk

#print axioms moving_offset_remainder_jet
#print axioms moving_offset_symbol_jet
end CriticalEmbedding.Convergence
end
