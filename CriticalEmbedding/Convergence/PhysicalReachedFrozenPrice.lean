import CriticalEmbedding.Convergence.PhysicalReachedRowRectangle

/-! The price of the full frozen row is a sum over the actual physical
columns, not an operator norm for an unspecified Schwartz solution. -/
noncomputable section
open Function Set LineDeriv
open scoped Classical LineDeriv Topology ContDiff
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08
variable {n : ℕ}
local notation "X" => E n
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def columnAttach (v : V →L[ℝ] ℂ) := ((ContinuousLinearMap.id ℂ ℂ).smulRight v)

def frozenRow (m : ℝ) (x f : Fin n → V →L[ℝ] ℂ) (A : SchwartzMap X ℂ) :
    SchwartzMap X (V →L[ℝ] ℂ) :=
  (∑ i, SchwartzMap.postcompCLM (columnAttach (x i)) (firstStep n false i A)) -
    (Complex.I * (m:ℂ)) • ∑ i, SchwartzMap.postcompCLM (columnAttach (f i)) (firstStep n true i A)

def frozenCoefficient (m : ℝ) (x f : Fin n → V →L[ℝ] ℂ) : ℝ :=
  (∑ i, ‖(columnAttach (x i)).restrictScalars ℝ‖) +
    ‖Complex.I*(m:ℂ)‖ * ∑ i, ‖(columnAttach (f i)).restrictScalars ℝ‖

private theorem complex_row_rect {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (K J : ℕ) (f : SchwartzMap X Y) :
    rowRect (n:=n) K J Y f = ((Finset.Iic (K,J)).sup (schwartzSeminormFamily ℂ X Y)) f := by
  dsimp only [rowRect]
  rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]; rfl

theorem frozen_row_price (K J : ℕ)
    (m : ℝ) (x f : Fin n → V →L[ℝ] ℂ) (A : SchwartzMap X ℂ)
    {L : ℝ} (paid : ∀ q i, rowRect (n:=n) K J ℂ (firstStep n q i A) ≤ L) :
    rowRect (n:=n) K J (V →L[ℝ] ℂ) (frozenRow m x f A) ≤
      frozenCoefficient m x f * ((2:ℝ)^K * L) := by
  let p := (Finset.Iic (K,J)).sup (schwartzSeminormFamily ℂ X (V →L[ℝ] ℂ))
  have bound (q : Bool) (g : Fin n → V →L[ℝ] ℂ) :
      p (∑ i, SchwartzMap.postcompCLM (columnAttach (g i)) (firstStep n q i A)) ≤
      (∑ i, ‖(columnAttach (g i)).restrictScalars ℝ‖) * ((2:ℝ)^K * L) := by
    rw [Finset.sum_mul]
    refine (Finset.map_sum_le_sum p _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [show p _ = _ from (complex_row_rect K J
      (SchwartzMap.postcompCLM (columnAttach (g i)) (firstStep n q i A))).symm]
    exact (postcompose_row_rectangle K J ((columnAttach (g i)).restrictScalars ℝ)
      (firstStep n q i A)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (paid q i) (by positivity)) (norm_nonneg _))
  rw [complex_row_rect]
  unfold frozenRow
  refine (map_sub_le_add p _ _).trans ?_
  rw [map_smul_eq_mul]
  exact (add_le_add (bound false x) (mul_le_mul_of_nonneg_left (bound true f) (norm_nonneg _))).trans_eq
    (by unfold frozenCoefficient; ring)

/-- The rectangular input set is picked just from n and the requested
jet orders. The paid pair uses an ordinary and a conjugate set of columns. -/
theorem full_row_rectangle (n K J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (m : ℝ) (x f u v : Fin n → Y →L[ℝ] ℂ) (A B : SchwartzMap (E n) ℂ),
      let p := (Finset.Iic (K+1,J+1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)
      rowRect (n:=n) K J (Y →L[ℝ] ℂ) (frozenRow m x f A + frozenRow m u v B) ≤
        (frozenCoefficient m x f + frozenCoefficient m u v) *
          ((2:ℝ)^K * (C * (p A + p B))) := by
  obtain ⟨C,hC,paid⟩ := first_step_rectangle n K J
  refine ⟨C,hC,?_⟩
  intro Y _ _ m x f u v A B p
  have first := frozen_row_price K J m x f A (L:=C*(p A + p B))
    (fun q i ↦ (paid q i A).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (apply_nonneg p B)) hC))
  have second := frozen_row_price K J m u v B (L:=C*(p A + p B))
    (fun q i ↦ (paid q i B).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (apply_nonneg p A)) hC))
  rw [add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add first second)

#print axioms full_row_rectangle
end CriticalEmbedding.Convergence.ReachedNormal
end
