import CriticalEmbedding.Feedback.HistoryCovectorMaps

/-! # A uniform price for the actual registered rows

Freeze the two reporting bases and a norm cap before choosing the
kernel. The old rows need only belong to the actual kernel. Express
their images under its isometric coordinates and the original
covectors in the frozen bases and pay both determinants once.
-/

noncomputable section
open Metric
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {J : Type*} [Fintype J] [DecidableEq J]
  {V S F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem history_basis_price (b : Module.Basis J ℝ V) (cap : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ v : J → V, (∀ j, ‖v j‖ ≤ cap) →
      |Matrix.det (Matrix.of fun i j => (b.coord i).toContinuousLinearMap (v j))| ≤ cost := by
  let det := fun v : J → V =>
    Matrix.det (Matrix.of fun i j => (b.coord i).toContinuousLinearMap (v j))
  have reg : Continuous (fun v => |det v|) := by
    apply Continuous.abs
    simp only [det,Matrix.det_apply',Matrix.of_apply]
    fun_prop
  obtain ⟨B,bound⟩ := (isCompact_closedBall (0 : J → V) |cap|).bddAbove_image reg.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro v small
  have norm : ‖v‖ ≤ |cap| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    (fun j => (small j).trans (le_abs_self _))
  have mem : v ∈ closedBall (0 : J → V) |cap| := by
    simpa only [mem_closedBall,dist_zero_right] using norm
  exact (bound ⟨v,mem,rfl⟩).trans (le_max_right _ _)

#print axioms history_basis_price

theorem history_frame_price (β : Module.Basis J ℝ V) (u : Module.Basis J ℝ F)
    (rowCap covCap : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ (K : Submodule ℝ S) (e : K ≃ₗᵢ[ℝ] F)
      (rows : J → S) (cov : J → V),
    (∀ i, rows i ∈ K) → (∀ i, ‖rows i‖ ≤ rowCap) → (∀ i, ‖cov i‖ ≤ covCap) →
    ∃ R B : Matrix J J ℝ, (∀ i, rows i = ∑ k, R i k • (e.symm (u k) : S)) ∧
      (∀ i, cov i = ∑ k, B k i • β k) ∧ |R.det*B.det| ≤ cost := by
  obtain ⟨p,hp,paid⟩ := history_basis_price u rowCap
  obtain ⟨q,hq,quoted⟩ := history_basis_price β covCap
  refine ⟨p*q,hp.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hq (zero_le_one.trans hp)),?_⟩
  intro K e rows cov inside small unit
  let v := fun i => e ⟨rows i,inside i⟩
  have bound (i) : ‖v i‖ ≤ rowCap := by
    unfold v
    rw [e.norm_map]
    exact small i
  let R : Matrix J J ℝ := fun i k => (u.coord k).toContinuousLinearMap (v i)
  let B : Matrix J J ℝ := fun k i => (β.coord k).toContinuousLinearMap (cov i)
  refine ⟨R,B,?_,fun i => (β.sum_repr (cov i)).symm,?_⟩
  · let lift : F →L[ℝ] S := K.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    intro i
    have same : lift (v i) = rows i := congrArg (fun z : K => (z : S))
      (e.symm_apply_apply ⟨rows i,inside i⟩)
    have rep := congrArg lift (u.sum_repr (v i)).symm
    rw [same,map_sum] at rep
    simp only [map_smul] at rep
    change rows i = ∑ k, (u.repr (v i)) k • lift (u k)
    exact rep
  · have r : |R.det| ≤ p := by
      have t := paid v bound
      change |R.transpose.det| ≤ p at t
      rwa [Matrix.det_transpose] at t
    have b : |B.det| ≤ q := quoted cov unit
    rw [abs_mul]
    exact mul_le_mul r b (abs_nonneg _) (zero_le_one.trans hp)

#print axioms history_frame_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
