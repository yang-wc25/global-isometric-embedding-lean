import CriticalEmbedding.Feedback.HistoryTotalFields
import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! The complete word on the installed total. The coefficient at a
retained position is the tested sign times the original square root
of the layer ratio. In particular, the second mass factor is never
inserted twice. -/
noncomputable section
open Set Function Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n stage levels : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

theorem owner_diagonal_direction {I : Type*} [Fintype I] (K : Submodule ℝ Y)
    {h : ℝ} (hp : 0 < h) (v : I → Y)
    (bound : |∑ i, ∑ j, (inner ℝ (v i) (v j) -
      inner ℝ (K.starProjection (v i)) (K.starProjection (v j)))| ≤ h^(blockExponent stage/8192)) :
    let y := ∑ i, v i
    ‖y-K.starProjection y‖ ≤ h^(blockExponent stage/16384) := by
  intro y
  have square : ‖y-K.starProjection y‖^2 ≤ h^(blockExponent stage/8192) := by
    rw [← real_inner_self_eq_norm_sq,← owner_projection_remainder]
    apply (le_abs_self _).trans
    unfold y
    simp only [map_sum,sum_inner]
    simpa only [inner_sum,Finset.sum_sub_distrib] using bound
  apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hp.le _)).mp
  rw [pow_two (h^(blockExponent stage/16384)),← Real.rpow_add hp,
    show blockExponent stage/16384+blockExponent stage/16384=blockExponent stage/8192 by ring]
  exact square

#print axioms owner_diagonal_direction

theorem owner_total_direction (family : Fin levels → PhysicalBand n M)
    (s : Fin levels → ℝ) (sn : ∀ i, 0 ≤ s i) (su : ∀ i, s i ≤ 1)
    (ob : OpenPartialHomeomorph M X) (z e : X) (K : Submodule ℝ Y)
    {h : ℝ} (hp : 0 < h) (limit : ℝ) :
    let vel := fun f : M → Y => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    (∀ t, ∀ a b : Fin (family t).count → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      let v := fun j => a j • vel ((family t).primary.realPosition j) +
        b j • vel ((family t).primary.imagPosition j)
      |∑ i, ∑ j, (inner ℝ (v i) (v j) -
        inner ℝ (K.starProjection (v i)) (K.starProjection (v j)))| ≤ h^(blockExponent stage/8192)) →
    let U := total family s
    ∀ a b : Fin U.weight.count → ℝ, (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
    let v := fun j => a j • vel (U.weight.realField j) + b j • vel (U.weight.imagField j)
    ∀ δ : Fin U.weight.count → ℝ, (∀ j, |δ j| ≤ 1) →
    let y := ∑ j, δ j • v j
    ‖y-K.starProjection y‖ ≤ (levels:ℝ)*h^(blockExponent stage/16384) := by
  intro vel paid U a b ha hb v δ unit y
  let coeff := fun (c : Fin U.weight.count → ℝ) (l : Label family) =>
    let j := (read family).symm l
    δ j*(c j*Real.sqrt (s l.1))
  have small (c : Fin U.weight.count → ℝ) (hc : ∀ j, |c j| ≤ limit) (l : Label family) :
      |coeff c l| ≤ limit := by
    unfold coeff
    dsimp only
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (unit _)).trans ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.sqrt_le_one.mpr (su _))).trans (hc _))
  let term := fun l : Label family =>
    coeff a l • vel ((family l.1).primary.realPosition l.2) +
    coeff b l • vel ((family l.1).primary.imagPosition l.2)
  let row := fun i => ∑ j, term ⟨i,j⟩
  have smul (m : ℝ) (f : M → Y) : vel (m • f) = m • vel f := by
    change fderiv ℝ (m • (f ∘ (ob.symm : X → M))) z e = _
    rw [fderiv_const_smul_field]
    rfl
  have regroup : y = ∑ i, row i := by
    calc
      _ = ∑ j, term (read family j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        obtain ⟨_,real,imag,_,_⟩ :=
          history_total_fields family s sn j univ (subset_univ _) (subset_univ _)
        change δ j • (a j • vel (U.weight.realField j) + b j • vel (U.weight.imagField j)) = _
        rw [real,imag,smul,smul,smul_add]
        simp only [term,coeff,Equiv.symm_apply_apply,smul_smul,mul_assoc]
      _ = ∑ l, term l := (read family).sum_comp term
      _ = _ := Fintype.sum_sigma term
  have bound (i : Fin levels) :
      ‖row i-K.starProjection (row i)‖ ≤ h^(blockExponent stage/16384) :=
    owner_diagonal_direction K hp (fun j => term ⟨i,j⟩)
      (paid i (fun j => coeff a ⟨i,j⟩) (fun j => coeff b ⟨i,j⟩)
        (fun j => small a ha ⟨i,j⟩) (fun j => small b hb ⟨i,j⟩))
  rw [regroup,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin levels, h^(blockExponent stage/16384) :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms owner_total_direction
end CriticalEmbedding.Feedback.PhysicalBand
