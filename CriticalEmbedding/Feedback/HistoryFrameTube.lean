import CriticalEmbedding.Feedback.HistoryChartPencil
import Upgrade.RankQSchurRank
import Upgrade.RankQSchurDifferential

/-! # One determinant budget on the whole measured tube

The set of nominated shapes need only be bounded. Every point in the
closure of its radius r tube is in an original radius 2r pivot chart.
This gives one price for all registered graph rows, before choosing
the physical shape, the isometric kernel frame or the measured word.
-/

noncomputable section
open Set Function Module Metric GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence CriticalEmbedding.Phase1

variable {n k : ℕ} {S F J : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Q" => CriticalEmbedding.E k
local notation "Cov" => StrongDual ℝ X
local notation "Shape" => S →L[ℝ] Q

theorem history_frame_tube (base : Shape) (row : Basis J ℝ base.ker)
    (nominal : Set (Shape)) {R r : ℝ} (rp : 0 < r)
    (bounded : ∀ z ∈ nominal, ‖z‖ ≤ R)
    (pivots : ∀ z ∈ nominal, ∀ B : Shape, ‖B-z‖ ≤ 2*r →
      (rankQBlockA base B).IsInvertible) :
    ∃ cap : ℝ, ∀ z ∈ nominal, ∀ B : Shape, ‖B-z‖ ≤ r →
      (rankQBlockA base B).IsInvertible ∧ ∀ i, ‖rankQKernelGraph base B (row i)‖ ≤ cap := by
  let tube := {B : Shape | ∃ z ∈ nominal, ‖B-z‖ ≤ r}
  have contains : tube ⊆ closedBall (0 : Shape) (r+R) := by
    rintro B ⟨z,hz,nearby⟩
    rw [mem_closedBall]
    exact (dist_triangle B z 0).trans (add_le_add (by rwa [dist_eq_norm])
      (by rw [dist_zero_right]; exact bounded z hz))
  have compact : IsCompact (closure tube) :=
    (isCompact_closedBall (0 : Shape) (r+R)).of_isClosed_subset isClosed_closure
      (closure_minimal contains isClosed_closedBall)
  have valid (B : Shape) (hB : B ∈ closure tube) : (rankQBlockA base B).IsInvertible := by
    obtain ⟨D₀,⟨z,hz,small⟩,close⟩ := Metric.mem_closure_iff.mp hB r rp
    apply pivots z hz
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle B D₀ z).trans (add_le_add close.le (by rwa [dist_eq_norm]))
  let rows := fun (B : Shape) (i : J) => rankQKernelGraph base B (row i)
  have smooth : ContinuousOn rows (closure tube) := by
    apply continuousOn_pi.mpr
    intro i B hB
    have inverse := (valid B hB).contDiffAt_map_inverse.comp B (rankQBlockA_contDiff base).contDiffAt
    have graph : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp
        (inverse.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (graph.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨cap,paid⟩ := compact.bddAbove_image smooth.norm
  refine ⟨cap,?_⟩
  intro z hz B close
  have mem : B ∈ closure tube := subset_closure (s:=tube) ⟨z,hz,close⟩
  exact ⟨valid B mem,fun i => (norm_le_pi_norm (rows B) i).trans (paid ⟨B,mem,rfl⟩)⟩

#print axioms history_frame_tube

theorem history_registered_frame_price (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis J ℝ Cov) (basis : Basis J ℝ F)
    (base : Shape) (row : Basis J ℝ base.ker)
    (nominal : Set (Shape)) {R r : ℝ} (rp : 0 < r)
    (bounded : ∀ z ∈ nominal, ‖z‖ ≤ R)
    (pivots : ∀ z ∈ nominal, ∀ B : Shape, ‖B-z‖ ≤ 2*r →
      (rankQBlockA base B).IsInvertible) (C : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ nominal, ∀ B : Shape, ‖B-z‖ ≤ r → Surjective B →
      ∀ (frame : B.ker ≃ₗᵢ[ℝ] F) (registered : J → Cov), (∀ i, ‖registered i‖ ≤ C) →
      ∀ ξ : Cov, |(nativeRegisteredPencilMatrix tensor registered
        (fun i => rankQKernelGraph base B (row i)) ξ).det| ≤
          fee * |(materialGridCenterMatrix tensor dual basis B frame ξ).det| := by
  obtain ⟨cap,bound⟩ := history_frame_tube base row nominal rp bounded pivots
  obtain ⟨fee,one,paid⟩ := history_frame_price (S:=S) dual basis cap C
  refine ⟨fee,one,?_⟩
  intro z hz B close onto frame registered small ξ
  obtain ⟨pivot,norm⟩ := bound z hz B close
  have ranks : finrank ℝ base.ker = finrank ℝ B.ker :=
    (finrank_eq_card_basis row).trans
      ((finrank_eq_card_basis basis).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have full : base.range = ⊤ := by
    have active := B.toLinearMap.finrank_range_add_finrank_ker
    rw [show B.toLinearMap.range = ⊤ from LinearMap.range_eq_top.mpr onto,finrank_top] at active
    have first := base.toLinearMap.finrank_range_add_finrank_ker
    apply Submodule.eq_top_of_finrank_eq
    omega
  let rows := fun i => rankQKernelGraph base B (row i)
  have member (i) : rows i ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B pivot (row i)).mpr
    apply Subtype.ext
    have perp : base.rangeᗮ = ⊥ := by simp [full]
    have gone := perp.le (rankQSchur base B (row i)).property
    simpa using gone
  obtain ⟨A,T,rewriteRows,rewriteCov,price⟩ :=
    paid B.ker frame rows registered member norm small
  have equal := nativeRegisteredPencilMatrix_change tensor dual registered
    (fun i => (frame.symm (basis i) : S)) rows A T rewriteRows rewriteCov ξ
  rw [history_center_matrix]
  change |(nativeRegisteredPencilMatrix tensor registered rows ξ).det| ≤ _
  rw [equal,abs_mul]
  exact mul_le_mul_of_nonneg_right price (abs_nonneg _)

#print axioms history_registered_frame_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
