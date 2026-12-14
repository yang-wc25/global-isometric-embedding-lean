import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass
import CriticalEmbedding.Feedback.BandSchedule

/-! Uniform summation of the normal projection error on two physical
lattices. The two widths, boxes and observations can all differ. One full
inverse loss per side is affordable even before using the positive
quadrature masses. The gate precedes both lattices. -/

noncomputable section
open Set Function Filter Metric
open scoped Classical Topology BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 1500000
variable {n stage k : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "V" => CriticalEmbedding.E k
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_lattice_weight (par : PhysicalFeedbackParameters n stage) {c : ℝ} (hc : 0 < c)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (r d : Pos) (mesh : (r:ℝ) = (d:ℝ)*h^par.β) (x : X)
    (S : Finset (Fin n → ℤ)) (v : ↥S → V) {B : ℝ} (nn : 0 ≤ B)
    (paid : ∀ i, h^par.η*‖v i‖ ≤
      B*Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i.val)‖^2)) :
    h^(par.η+(n:ℝ)*par.β)*(∑ i, ‖v i‖) ≤
      B*(exists_original_gaussian_grid_mass n c hc).choose := by
  let value := fun i : Fin n → ℤ =>
    Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2)
  have narrow : (r:ℝ) ≤ d := mesh.trans_le (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one hp.le small par.beta_pos.le))
  have width : ((r:ℝ)/d)^n = h^((n:ℝ)*par.β) := by
    rw [mesh,mul_comm (d:ℝ),mul_div_cancel_right₀ _ d.property.ne',← Real.rpow_natCast,
      ← Real.rpow_mul hp.le,mul_comm par.β]
  have aggregate : h^par.η*(∑ i, ‖v i‖) ≤ B*(∑ i ∈ S, value i) := by
    rw [← Finset.sum_coe_sort S value,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => paid i)
  have mass := ((exists_original_gaussian_grid_mass n c hc).choose_spec.2 r d x
    d.property narrow).2.2 S
  calc
    _ = ((r:ℝ)/d)^n * (h^par.η*(∑ i, ‖v i‖)) := by
      rw [width,Real.rpow_add hp,mul_assoc,mul_left_comm]
    _ ≤ ((r:ℝ)/d)^n * (B*(∑ i ∈ S, value i)) :=
      mul_le_mul_of_nonneg_left aggregate (pow_nonneg (div_nonneg r.property.le d.property.le) _)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left mass nn

#print axioms owner_lattice_weight

theorem owner_cross_entry (par : PhysicalFeedbackParameters n stage) (cost M N : ℝ) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      h ≤ 1 ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        h^(par.η+(n:ℝ)*par.β)*a ≤ M → h^(par.η+(n:ℝ)*par.β)*b ≤ N →
        4*cost^2*h^(blockExponent stage/320)*a*b ≤ h^(blockExponent stage/1024) := by
  let e := blockExponent stage
  let loss := par.η+(n:ℝ)*par.β
  have ep : 0 < e := blockExponent_pos _
  have reserve : e/1024 + e/3072 + loss + loss ≤ e/320 := by
    have det := par.determinant_loss
    unfold physicalFeedbackMargin at det
    unfold loss e
    linarith only [det,blockExponent_pos stage,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      par.beta_pos.le]
  let fee := 4*cost^2*M*N
  have down : Tendsto (fun h : ℝ => fee * h^(e/3072)) (𝓝[>] 0) (𝓝 0) := by
    have pos : 0 < e/3072 := by positivity
    have rise : Tendsto (fun h : ℝ => h^(e/3072)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,Real.zero_rpow pos.ne'] using
        (Real.continuous_rpow_const pos.le).continuousAt.continuousWithinAt
          (x:=(0:ℝ)) (s:=Ioi 0)
    simpa using rise.const_mul fee
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp (down.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨⟨min 1 (g/2),lt_min one_pos (half_pos pg)⟩,?_⟩
  intro h hp room
  have small : h ≤ 1 := room.trans (min_le_left ..)
  have charge : fee*h^(e/3072) ≤ 1 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (room.trans (min_le_right ..)).trans_lt (half_lt_self pg)
  refine ⟨small,?_⟩
  intro a b ha hb ma nb
  have lower : 0 ≤ h^loss := Real.rpow_nonneg hp.le _
  have pair : h^loss*a*(h^loss*b) ≤ M*N :=
    mul_le_mul ma nb (mul_nonneg lower hb) ((mul_nonneg lower ha).trans ma)
  calc
    _ ≤ 4*cost^2*h^(e/1024 + e/3072 + loss + loss)*a*b := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small reserve)
          (by positivity)) ha) hb
    _ = (4*cost^2*h^(e/1024)*h^(e/3072))*(h^loss*a*(h^loss*b)) := by
      rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp]
      ring
    _ ≤ (4*cost^2*h^(e/1024)*h^(e/3072))*(M*N) :=
      mul_le_mul_of_nonneg_left pair (by positivity)
    _ = (fee*h^(e/3072))*h^(e/1024) := by unfold fee; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) charge

#print axioms owner_cross_entry
end CriticalEmbedding.Feedback.PhysicalBand
