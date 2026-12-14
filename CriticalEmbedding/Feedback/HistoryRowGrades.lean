import CriticalEmbedding.Feedback.NormalPriceRows

/-! # Observer orders of a purchased room

Only the measured row order is used for the frame and the high jets.
The unweighted slope comes from the separately measured derivative.
The correction may supply the map jets at a higher order.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation Endpoint CriticalEmbedding.Phase1
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_row_grades {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {F : M → Y} {own : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S k F own σ} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {Q J : ℕ} {room : Set X} {t row inverse : ℝ}
    (price : PurchasedNormalRowBounds N metric Q room t row inverse)
    (v : Pos) (fits : (v:ℝ) ≤ 2*t) (order : J ≤ Q) {Z : Set X} (inside : Z ⊆ room) :
    WeightedJetBound 1 ⟨1,one_pos⟩ Z N.row row ∧
    WeightedJetBound J v Z N.row row ∧ WeightedJetBound J v Z N.frame 2 ∧
    ∀ z ∈ Z, RightInverse (metricRowRightInverse metric (N.row z)) (N.row z) ∧
      ‖metricRowRightInverse metric (N.row z)‖ ≤ inverse := by
  obtain ⟨rows,changeRow,frames⟩ := price.2 v fits Z inside
  refine ⟨⟨rows.1,?_⟩,⟨rows.1,fun j hj => rows.2 j (hj.trans order)⟩,
    ⟨frames.1,fun j hj => frames.2 j (hj.trans order)⟩,?_⟩
  · intro j hj z hz
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · simpa only [pow_zero,one_mul] using rows.2 0 (Nat.zero_le _) z hz
    · simpa only [one_pow,one_mul,norm_iteratedFDeriv_one,pow_zero,norm_iteratedFDeriv_zero] using
        changeRow.2 0 (Nat.zero_le _) z hz
  · intro z hz
    have receipt := price.1 z (inside hz)
    exact ⟨receipt.2.1,receipt.2.2.1⟩

/-- Construct the open domain from the actual lower Gram estimate,
including when the observed set is empty. -/
theorem history_observer_immersion {p : ℕ} (f : X → CriticalEmbedding.E p) {O Z : Set X}
    (opened : IsOpen O) (inside : Z ⊆ O) (smooth : ContDiffOn ℝ ∞ f O)
    {α : ℝ} (pos : 0 < α)
    (gram : ∀ x ∈ Z, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) :
    ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧ U ⊆ O ∧ ∀ y ∈ U, Injective (fderiv ℝ f y) := by
  let W := ⋃ x : Z, ball (fderiv ℝ f x.val) α
  have op : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have differentiable := (smooth.fderiv_of_isOpen opened (m:=∞) (by simp)).continuousOn
  refine ⟨O ∩ (fderiv ℝ f) ⁻¹' W,differentiable.isOpen_inter_preimage opened op,
    fun x hx => ⟨inside hx,mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self pos⟩⟩,inter_subset_left,?_⟩
  intro y hy u v eqn
  obtain ⟨x,close⟩ := mem_iUnion.mp hy.2
  have nearBy : ‖fderiv ℝ f x.val - fderiv ℝ f y‖ < α := by
    rw [←dist_eq_norm,dist_comm]
    exact mem_ball.mp close
  by_contra neq
  have floor : α*‖u-v‖ ≤ ‖fderiv ℝ f x.val (u-v)‖ :=
    (sq_le_sq₀ (mul_nonneg pos.le (norm_nonneg _)) (norm_nonneg _)).mp
      (by rw [mul_pow]; exact gram x.val x.property (u-v))
  have bound := (fderiv ℝ f x.val - fderiv ℝ f y).le_opNorm (u-v)
  rw [ContinuousLinearMap.sub_apply,show fderiv ℝ f y (u-v) = 0 by
    rw [map_sub,eqn,sub_self],sub_zero] at bound
  exact (not_lt_of_ge (floor.trans bound))
    (mul_lt_mul_of_pos_right nearBy (norm_pos_iff.mpr (sub_ne_zero.mpr neq)))

#print axioms history_row_grades
#print axioms history_observer_immersion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
