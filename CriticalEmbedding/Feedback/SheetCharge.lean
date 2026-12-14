import CriticalEmbedding.Feedback.StencilOrder

/-! Convert the angular, lattice and mask errors of a single sheet
to one power on every band, with a constant fixed before the scale. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Filter Convergence Installation
open scoped Topology BigOperators
set_option maxHeartbeats 900000
variable {n stage : ℕ} {levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}


def sheetCharge (J P : ℕ) (A U B Q D₀ cost : ℝ) :=
  (2:ℝ)^J*cost*(Q*(A^(P+1)+1)) + 4*(D₀*cost*(U*B))

theorem sheet_charge_nonneg (J P : ℕ) {A U B Q D₀ cost : ℝ}
    (na : 0 ≤ A) (nu : 0 ≤ U) (nb : 0 ≤ B) (nq : 0 ≤ Q)
    (nd : 0 ≤ D₀) (nc : 0 ≤ cost) : 0 ≤ sheetCharge J P A U B Q D₀ cost := by
  unfold sheetCharge
  positivity

theorem sheet_charge_price (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {q : ℕ} (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (i : Fin levels) (r d v u : Pos)
    (prior : (v:ℝ) = bandWidth par levels h i.val)
    (width : (d:ℝ) = bandWidth par levels h (i.val+1))
    (mesh : (r:ℝ) ≤ (d:ℝ) * h^par.β)
    (mask : 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ))
    (J P N : ℕ) (ap : q ≤ P+1) (lp : q ≤ N)
    {A U B Q D₀ cost mass ρ : ℝ} (na : 0 ≤ A) (nu : 0 ≤ U) (nb : 0 ≤ B) (nq : 0 ≤ Q)
    (nd : 0 ≤ D₀) (nc : 0 ≤ cost) (nm : 0 ≤ mass) (angle : ρ ∈ Icc (0:ℝ) (A*h^par.β)) :
    (2:ℝ)^J*cost*(mass*(Q*(ρ^(P+1)+((r:ℝ)/d)^N))) +
      mass*(D₀*cost*(U*B)*((d:ℝ)/u)) ≤
      mass*sheetCharge J P A U B Q D₀ cost * h^(blockExponent stage/640) := by
  let gain := h^(blockExponent stage/640)
  obtain ⟨first,powers,pay⟩ := stencil_uniform_bounds par pos order hp small i r d v u prior width mesh mask
  have angles : ρ^(P+1) ≤ A^(P+1)*gain := pay A na ρ angle (P+1) ap
  have lattice : ((r:ℝ)/d)^N ≤ gain := (powers N lp).2.1
  calc
    _ ≤ (2:ℝ)^J*cost*(mass*(Q*(A^(P+1)*gain+gain))) + mass*(D₀*cost*(U*B)*(4*gain)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add angles lattice) nq) nm) (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left first (by positivity)) nm
    _ = _ := by unfold gain sheetCharge; ring

#print axioms sheet_charge_nonneg
#print axioms sheet_charge_price
end CriticalEmbedding.Feedback
