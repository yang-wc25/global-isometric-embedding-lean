import CriticalEmbedding.Feedback.HistoryPencilMotion
import CriticalEmbedding.Feedback.HistoryRowGrades

/-! # The measured owner row at the receiver

Spend the unscaled first derivative along the segment from the tested
lattice point to the observation center in the owner chart. Then
transport this second row to the observing chart. A single covector
appears throughout the first step and is pulled back in the second.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Installation Endpoint
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Cov" => StrongDual ℝ X

theorem history_row_motion (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X) (atlasBound cap : ℝ) :
    ∃ chartFee : ℝ, 1 ≤ chartFee ∧ ∃ moveFee : ℝ, 1 ≤ moveFee ∧
    ∀ {k order : ℕ} {F : M → Y} {own : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F own σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
      (room : Set X) (t row inverse : ℝ), 0 < t →
      PurchasedNormalRowBounds N metric order room t row inverse →
      ∀ (c : X) (r : ℝ), closedBall c r ⊆ room → room ⊆ N.domain →
      ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r,
      ∀ (A K : X →L[ℝ] X), A.comp K = ContinuousLinearMap.id ℝ X → ‖A‖ ≤ atlasBound → ‖K‖ ≤ atlasBound →
      ∀ grid : S →L[ℝ] CriticalEmbedding.E k,
      grid = (N.row z).comp (historyStress tensor A) → Surjective grid →
      let motion := inverse*(row*‖z-y‖)
      motion ≤ 1 →
      ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (ξ : Cov), ‖ξ‖ ≤ cap →
      ∀ δ : ℝ, moveFee*(chartFee*(2*δ)+motion) ≤
        |(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
      ∃ e : grid.ker ≃ₗᵢ[ℝ] X, 2*δ ≤
        |(materialGridCenterMatrix tensor dual basis grid e (ξ.comp A)).det| := by
  obtain ⟨C,one,transport⟩ := history_chart_pencil tensor dual basis atlasBound
  obtain ⟨P,paid,shift⟩ := history_pencil_motion tensor dual basis cap
  refine ⟨C,one,P,paid,?_⟩
  intro k order F own σ N metric room t row inverse tp price c r inside domain y hy z hz
    A K cancel forward back grid equal onto motion fit old ξ small δ floor
  let ball₀ := closedBall c r
  have within : ball₀ ⊆ N.domain := inside.trans domain
  obtain ⟨low,_,_,right⟩ := history_row_grades price ⟨t,tp⟩ (show t ≤ 2*t by linarith only [tp])
    (le_refl order) inside
  have derivative (w) (hw : w ∈ ball₀) : ‖fderiv ℝ N.row w‖ ≤ row := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl w hw
  have move := (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (within hw))).differentiableAt
      (by simp)) derivative hy hz
  let sec := metricRowRightInverse metric (N.row z)
  obtain ⟨exactRight,priceRight⟩ := right z hz
  have bounded : ‖sec‖*‖N.row z-N.row y‖ ≤ motion :=
    mul_le_mul priceRight move (norm_nonneg _) ((norm_nonneg sec).trans priceRight)
  let model := (physicalKernelEuclideanRead (N.row y) (N.onto y (within hy))).symm.trans old
  let mid := (physicalKernelEuclideanRead (N.row z) (N.onto z (within hz))).trans model
  let e := (physicalKernelEuclideanRead grid onto).trans model
  have first := shift (N.row y) (N.row z) sec exactRight (bounded.trans fit) old mid ξ small
  have second := transport A K cancel forward back (N.row z) grid equal mid e ξ
  refine ⟨e,?_⟩
  by_contra! failure
  have strict := add_lt_add_of_lt_of_le
    (lt_of_le_of_lt second (mul_lt_mul_of_pos_left failure (zero_lt_one.trans_le one))) bounded
  exact (not_lt_of_ge (floor.trans first)) (mul_lt_mul_of_pos_left strict (zero_lt_one.trans_le paid))

#print axioms history_row_motion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
