import CriticalEmbedding.Feedback.PhysicalOwnerWord
import CriticalEmbedding.Feedback.BandAssembly

/-! Sum the retained layers at the original geometric weights. The
bound is independent of the number of bands. In particular no factor
equal to the final layer count has to enter an earlier price. -/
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

theorem owner_geometric_direction (family : Fin levels → PhysicalBand n M)
    (ob : OpenPartialHomeomorph M X) (z e : X) (K : Submodule ℝ Y)
    {h : ℝ} (hp : 0 < h) (limit : ℝ) :
    let vel := fun f : M → Y => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    (∀ t, ∀ a b : Fin (family t).count → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      let v := fun j => a j • vel ((family t).primary.realPosition j) +
        b j • vel ((family t).primary.imagPosition j)
      |∑ i, ∑ j, (inner ℝ (v i) (v j) -
        inner ℝ (K.starProjection (v i)) (K.starProjection (v j)))| ≤ h^(blockExponent stage/8192)) →
    let q := h^(blockExponent stage/8192)
    let s := fun t : Fin levels => (h^(blockExponent stage/4096))^t.val
    q ≤ 1/2 →
    let U := total family s
    ∀ a b : Fin U.weight.count → ℝ, (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
    let v := fun j => a j • vel (U.weight.realField j) + b j • vel (U.weight.imagField j)
    ∀ δ : Fin U.weight.count → ℝ, (∀ j, |δ j| ≤ 1) →
    let y := ∑ j, δ j • v j
    ‖y-K.starProjection y‖ ≤ 2*h^(blockExponent stage/16384) := by
  intro vel paid q s small U a b ha hb v δ unit y
  let γ := h^(blockExponent stage/16384)
  have gn : 0 ≤ γ := Real.rpow_nonneg hp.le _
  have qn : 0 ≤ q := Real.rpow_nonneg hp.le _
  have sn (t : Fin levels) : 0 ≤ s t := pow_nonneg (Real.rpow_nonneg hp.le _) _
  have root (t : Fin levels) : Real.sqrt (s t) = q^t.val := by
    have eq : q^2 = h^(blockExponent stage/4096) := by
      unfold q
      rw [pow_two,← Real.rpow_add hp,show blockExponent stage/8192+
        blockExponent stage/8192=blockExponent stage/4096 by ring]
    unfold s
    rw [← eq,← pow_mul,Nat.mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg qn _)]
  let coeff := fun (c : Fin U.weight.count → ℝ) (l : Label family) =>
    let j := (read family).symm l
    δ j*c j
  have cap (c : Fin U.weight.count → ℝ) (hc : ∀ j, |c j| ≤ limit) (l : Label family) :
      |coeff c l| ≤ limit := by
    simp only [coeff,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit _)).trans (hc _)
  let term := fun l : Label family =>
    coeff a l • vel ((family l.1).primary.realPosition l.2) +
    coeff b l • vel ((family l.1).primary.imagPosition l.2)
  let row := fun i => ∑ j, term ⟨i,j⟩
  have smul (m : ℝ) (f : M → Y) : vel (m • f) = m • vel f := by
    change fderiv ℝ (m • (f ∘ (ob.symm : X → M))) z e = _
    rw [fderiv_const_smul_field]
    rfl
  have regroup : y = ∑ t : Fin levels, q^t.val • row t := by
    let test := fun l : Label family => q^l.1.val • term l
    calc
      _ = ∑ j, test (read family j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        obtain ⟨_,real,imag,_,_⟩ :=
          history_total_fields family s sn j univ (subset_univ _) (subset_univ _)
        change δ j • (a j • vel (U.weight.realField j) + b j • vel (U.weight.imagField j)) = _
        rw [real,imag,smul,smul,root]
        simp only [test,term,coeff,Equiv.symm_apply_apply,smul_add,smul_smul]
        congr 2 <;> ring
      _ = ∑ l, test l := (read family).sum_comp test
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [row,Finset.smul_sum,test]
  have bound (i : Fin levels) : ‖row i-K.starProjection (row i)‖ ≤ γ :=
    owner_diagonal_direction K hp (fun j => term ⟨i,j⟩)
      (paid i (fun j => coeff a ⟨i,j⟩) (fun j => coeff b ⟨i,j⟩)
        (fun j => cap a ha ⟨i,j⟩) (fun j => cap b hb ⟨i,j⟩))
  rw [regroup,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin levels, |q^i.val| * (2*γ/2) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,show 2*γ/2=γ by ring]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
    _ ≤ _ := geometric_charge levels qn small (mul_nonneg (by norm_num) gn)

#print axioms owner_geometric_direction
end CriticalEmbedding.Feedback.PhysicalBand
