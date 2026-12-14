import CriticalEmbedding.Feedback.PhysicalOwnerAngles

/-! Lift uniform scalar variation to operator norm variation before
the coordinate change and the integer stress reader are applied. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)
local notation "Form" => ChartForm X

private abbrev ownerTensorDual (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m) (F := ℝ)
attribute [local instance 2300] ownerTensorDual

private abbrev ownerTensorTensor (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m)
    (F := CriticalEmbedding.E m →L[ℝ] ℝ)
attribute [local instance 2300] ownerTensorTensor

private theorem owner_basis_norm {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (T : X →L[ℝ] V) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
  intro b
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x hx
  rw [← b.sum_repr x,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [map_smul,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((PiLp.norm_apply_le (b.repr x) i).trans_eq ((b.repr.norm_map x).trans hx))

theorem owner_tensor_variation {G : Type*} (S : Finset G) (Q : G → Form) (B : ℝ)
    (read : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∑ m ∈ S, |Q m x y|) ≤ B) :
    (∑ m ∈ S, ‖Q m‖) ≤ (n:ℝ)^2*B := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have unit (i : Fin n) : ‖b i‖ ≤ 1 := (b.orthonormal.1 i).le
  have expand (m : G) : ‖Q m‖ ≤ ∑ i, ∑ j, |Q m (b i) (b j)| := by
    refine (owner_basis_norm (Q m)).trans (Finset.sum_le_sum ?_)
    intro i _
    simpa only [Real.norm_eq_abs] using owner_basis_norm (Q m (b i))
  calc
    _ ≤ ∑ m ∈ S, ∑ i, ∑ j, |Q m (b i) (b j)| := Finset.sum_le_sum (fun m _ => expand m)
    _ = ∑ i, ∑ m ∈ S, ∑ j, |Q m (b i) (b j)| := Finset.sum_comm
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => read (b i) (b j) (unit i) (unit j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms owner_tensor_variation

theorem owner_folded_tensor_variation (F P : Register → Form × Form) (B : ℝ)
    (read : ∀ S : Finset Register, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ m ∈ S, |(F m).1 x y-(P m).1 x y|) ≤ 2*B ∧
      (∑ m ∈ S, |(F m).2 x y-(P m).2 x y|) ≤ 2*B) :
    let real := fun (Q : Register → Form × Form) m => -((Q m).1+(Q (-m)).1)
    let imag := fun (Q : Register → Form × Form) m => (Q m).2-(Q (-m)).2
    ∀ S : Finset Register,
      (∑ m ∈ S, (‖real F m-real P m‖ + ‖imag F m-imag P m‖)) ≤ (n:ℝ)^2*(8*B) := by
  intro real imag S
  let inv : Register ↪ Register := ⟨fun m => -m,neg_injective⟩
  let A := fun m => (F m).1-(P m).1
  let C := fun m => (F m).2-(P m).2
  let fee := fun m => ‖A m‖ + ‖C m‖
  have price (T : Finset Register) : (∑ m ∈ T, fee m) ≤ (n:ℝ)^2*(4*B) := by
    have first := owner_tensor_variation T A (2*B) (fun x y hx hy => by
      simpa only [A,ContinuousLinearMap.sub_apply] using (read T x y hx hy).1)
    have second := owner_tensor_variation T C (2*B) (fun x y hx hy => by
      simpa only [C,ContinuousLinearMap.sub_apply] using (read T x y hx hy).2)
    unfold fee
    rw [Finset.sum_add_distrib]
    exact (add_le_add first second).trans_eq (by ring)
  have both : (∑ m ∈ S, (fee m+fee (-m))) ≤ (n:ℝ)^2*(8*B) := by
    have other := price (S.map inv)
    rw [Finset.sum_map] at other
    rw [Finset.sum_add_distrib]
    exact (add_le_add (price S) other).trans_eq (by ring)
  refine le_trans (Finset.sum_le_sum ?_) both
  intro m _
  have re : real F m-real P m = -(A m+A (-m)) := by unfold real A; abel
  have im : imag F m-imag P m = C m-C (-m) := by unfold imag C; abel
  rw [re,im,norm_neg]
  exact (add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans_eq (by unfold fee; ring)

#print axioms owner_folded_tensor_variation
end CriticalEmbedding.Feedback.PhysicalBand
