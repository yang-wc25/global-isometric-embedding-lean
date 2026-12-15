import CriticalEmbedding.Feedback.FreshGramCorrection

/-! Reuse one full-support angular law at every width.  The nodes, collars
and geometric phases stay fixed.  Only the nonnegative physical gains are
changed, by a common factor between one half and three halves. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory Filter
open scoped Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {Ω V : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (μ : Measure Ω) [IsFiniteMeasure μ] (m : Ω → V) (cm : Continuous m)
local notation "DualV" => V →L[ℝ] ℝ

include cm in
/-- The base columns include their original quadrature weights, and the
new columns include their new weights and any contractual gain. Integrating
products of two listed moments exactly on the original rule suffices.
An error in the *actual* columns is paid in their summed norm, with no
factor depending on the number of physical addresses. -/
theorem fresh_finite_moment_repair [μ.IsOpenPosMeasure]
    (faithful : ∀ l : DualV, (∀ x, l (m x) = 0) → l = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type*} [Fintype ι]
      (x : ι → Ω) (base fresh : ι → V),
      (∀ l : DualV, (∑ j, l (m (x j)) • base j) = ∫ z, l (m z) • m z ∂μ) →
      (∑ j, ‖fresh j - base j‖) ≤ ε →
      ∃! l : DualV, ‖l‖ ≤ B * ‖(∑ j, base j) - ∑ j, fresh j‖ ∧
        (∀ z, |l (m z)| ≤ 1/2) ∧
        (∑ j, (1 + l (m (x j))) • fresh j) = ∑ j, base j := by
  obtain ⟨A,ap,coercive⟩ := fresh_moment_coercive μ m cm faithful
  obtain ⟨M,price⟩ := isCompact_univ.exists_bound_of_continuousOn (f:=m) cm.continuousOn
  let C := 1 + |M|
  have cp : 0 < C := by unfold C; positivity
  have bound (z) : ‖m z‖ ≤ C :=
    (price z (mem_univ _)).trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
  let ε := 1/(4*A*C)
  have ep : 0 < ε := by unfold ε; positivity
  have bill : A*ε*C = 1/4 := by unfold ε; field_simp <;> ring
  refine ⟨ε,ep,2*A,by positivity,?_⟩
  intro ι inst x base fresh exactRule small
  let G : (DualV) →ₗ[ℝ] V := {
    toFun := fun l => ∑ j, l (m (x j)) • fresh j
    map_add' := fun l k => by
      simp only [ContinuousLinearMap.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun r l => by
      change (∑ j, (r • l) (m (x j)) • fresh j) = r • ∑ j, l (m (x j)) • fresh j
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul] }
  have lower (l : DualV) : ‖l‖ ≤ 2*A*‖G l‖ := by
    let old := ∑ j, l (m (x j)) • base j
    have o : ‖l‖ ≤ A * ‖old‖ := by
      unfold old
      rw [exactRule l]
      exact coercive l
    have delta : G l - old = ∑ j, l (m (x j)) • (fresh j - base j) := by
      simp only [smul_sub,Finset.sum_sub_distrib] <;> rfl
    have gap : A * ‖G l - old‖ ≤ (1/4)*‖l‖ := by
      rw [delta]
      calc
        _ ≤ A*(∑ j, ‖l (m (x j)) • (fresh j - base j)‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) ap.le
        _ ≤ A*(∑ j, (‖l‖*C)*‖fresh j - base j‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ap.le
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right ((l.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))) (norm_nonneg _)
        _ ≤ A*((‖l‖*C)*ε) := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity)) ap.le
        _ = (A*ε*C)*‖l‖ := by ring
        _ = _ := by rw [bill]
    have triangle := norm_sub_le (G l) (G l - old)
    rw [sub_sub_cancel] at triangle
    have tri := mul_le_mul_of_nonneg_left triangle ap.le
    linarith [norm_nonneg l]
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    change G l = 0 at hl
    have h := lower l
    rw [hl,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=G) fresh_gram_dim).mp inj
  let deficit := (∑ j, base j) - ∑ j, fresh j
  have normdef : ‖deficit‖ ≤ ε := by
    unfold deficit
    rw [norm_sub_rev,← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans small
  have eqn (l : DualV) :
      (∑ j, (1+l (m (x j))) • fresh j) = ∑ j, base j ↔ G l = deficit := by
    simp only [add_smul,one_smul,Finset.sum_add_distrib]
    rw [add_comm,←eq_sub_iff_add_eq] <;> rfl
  obtain ⟨l,hl⟩ := sur deficit
  have fee : ‖l‖ ≤ 2*A*‖deficit‖ := (lower l).trans_eq (by rw [hl])
  refine ⟨l,⟨fee,?_,(eqn l).2 hl⟩,?_⟩
  · intro z
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖l‖ * ‖m z‖ := l.le_opNorm _
      _ ≤ (2*A*ε)*C := mul_le_mul
        (fee.trans (mul_le_mul_of_nonneg_left normdef (by positivity))) (bound z)
        (norm_nonneg _) (by positivity)
      _ = _ := by linarith
  · intro k hk
    exact inj (((eqn k).1 hk.2.2).trans hl.symm)

include cm in
/-- Only the mass missing from the exact positive rule is needed to
repair the entire table. In particular there is no reciprocal of an
individual divisor or of a cubature weight in the cost. -/
theorem fresh_finite_mass_repair [μ.IsOpenPosMeasure]
    (faithful : ∀ l : DualV, (∀ x, l (m x) = 0) → l = 0) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ {ι : Type*} [Fintype ι]
      (x : ι → Ω) (w : ι → ℝ) (H : Ω → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, H (x i) ∈ Icc (0:ℝ) 1) →
      (∀ l : DualV, (∑ i, l (m (x i)) • (w i • m (x i))) = ∫ z, l (m z) • m z ∂μ) →
      let missing := ∑ i, w i * (1-H (x i))
      missing ≤ ε →
      ∃ l : DualV, ‖l‖ ≤ C*missing ∧ (∀ z, |l (m z)| ≤ 1/2) ∧
        (∑ i, (w i * (H (x i) * (1 + l (m (x i))))) • m (x i)) =
          ∑ i, w i • m (x i) := by
  obtain ⟨δ,dp,B,bp,work⟩ := fresh_finite_moment_repair μ m cm faithful
  obtain ⟨M,price⟩ := isCompact_univ.exists_bound_of_continuousOn (f:=m) cm.continuousOn
  let A := 1 + |M|
  have ap : 0 < A := by unfold A; positivity
  have bound (z) : ‖m z‖ ≤ A :=
    (price z (mem_univ _)).trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨δ/A,by positivity,B*A,by positivity,?_⟩
  intro ι inst x w H wn cut gram missing small
  let base := fun i => w i • m (x i)
  let fresh := fun i => (w i * H (x i)) • m (x i)
  have loss : (∑ i, ‖fresh i - base i‖) ≤ A*missing := by
    unfold missing
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [fresh,base]
    have nn : 0 ≤ w i * (1-H (x i)) := mul_nonneg (wn i) (sub_nonneg.mpr (cut i).2)
    rw [norm_sub_rev,←sub_smul,show w i - w i * H (x i) = w i * (1 - H (x i)) by ring,norm_smul,Real.norm_eq_abs,abs_of_nonneg nn,mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _) nn
  have budget : A*missing ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ ap).mp small
  obtain ⟨l,⟨fee,limit,hit⟩,_⟩ := work x base fresh gram (loss.trans budget)
  have deficit : ‖(∑ i, base i) - ∑ i, fresh i‖ ≤ A*missing := by
    rw [norm_sub_rev,←Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans loss
  refine ⟨l,?_,limit,Eq.trans ?_ hit⟩
  · rw [mul_assoc]
    exact fee.trans (mul_le_mul_of_nonneg_left deficit bp.le)
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fresh
  rw [smul_smul]
  congr 1
  ring

/-- A single correction pays every linear reading jointly, including
signed higher-order history errors and all rival chart components. -/
theorem fresh_finite_test {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → Ω) (w : ι → ℝ) (H : Ω → ℝ) (wn : ∀ i, 0 ≤ w i)
    (l : DualV) (small : ∀ z, |l (m z)| ≤ 1/2)
    (hit : (∑ i, (w i * (H (x i)*(1+l (m (x i))))) • m (x i)) = ∫ z, m z ∂μ)
    (L : V →ₗ[ℝ] E) (q : ι → E) :
    ‖(∑ i, (w i*(1+l (m (x i)))) • q i) - L (∫ z, m z ∂μ)‖ ≤
      (3/2:ℝ)*(∑ i, w i * ‖q i - H (x i) • L (m (x i))‖) := by
  rw [← hit,map_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  let t := 1+l (m (x i))
  obtain ⟨lo,hi⟩ := abs_le.mp (small (x i))
  have tp : 0 ≤ t := by unfold t; linarith
  have tu : t ≤ 3/2 := by unfold t; linarith
  rw [map_smul,show w i * (H (x i) * (1+l (m (x i)))) = w i * t * H (x i) by
    unfold t; ring,mul_smul (w i*t) (H (x i)) (L (m (x i)))]
  change ‖(w i*t) • q i - (w i*t) • (H (x i) • L (m (x i)))‖ ≤ _
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wn i) tp),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right tu (wn i))
    (norm_nonneg _)

#print axioms fresh_finite_moment_repair
#print axioms fresh_finite_mass_repair
#print axioms fresh_finite_test
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
