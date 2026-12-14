import CriticalEmbedding.Feedback.HistoryFrameTube
import CriticalEmbedding.Feedback.HistoryRetainedWords
import CriticalEmbedding.Feedback.HistoryRowGrades

/-! # The tested determinant at a retained physical anchor

Buy the comparison on a finite list of pivot charts. A measured row at
a room center may use any member of that list. The derivative estimate
on the same room then places the retained anchor in the corresponding
tube. Its own surjective row supplies the isometric kernel coordinates.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Installation Endpoint
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E (criticalDim n - n)
local notation "Shape" => S →L[ℝ] Q
local notation "Cov" => StrongDual ℝ X
local notation "Pos" => {v : ℝ // 0 < v}

/-- At full normal rank the kernel has exactly the dimension of the source.
The stress coordinates need only be a linear equivalence. -/
def taylorKernelRead (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : Shape) (onto : Surjective B) : B.ker ≃ₗᵢ[ℝ] X := by
  have full : finrank ℝ S = criticalDim n := tensor.finrank_eq.trans (by
    simpa only [finrank_euclideanSpace_fin,criticalDim] using symmetricSquare_finrank X)
  have ample : n ≤ criticalDim n := by
    unfold criticalDim
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    cases n with
    | zero => simp
    | succ i => exact Nat.mul_le_mul_left _ (by omega)
  have dim := (physicalKernelEuclideanRead B onto).toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,full] at dim
  have rank : finrank ℝ B.ker = n := dim.trans (by omega)
  exact ((stdOrthonormalBasis ℝ B.ker).reindex (finCongr rank)).repr

variable {Tag : Type*} [Fintype Tag]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (base : Tag → S →L[ℝ] CriticalEmbedding.E (criticalDim n - n))
  (rows : ∀ t, Basis (Fin n) ℝ (base t).ker)
  (registered : Tag → Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (nominal : Tag → Set (S →L[ℝ] CriticalEmbedding.E (criticalDim n - n)))
  {r : ℝ} (rp : 0 < r) (bound : Tag → ℝ)
  (bounded : ∀ t, ∀ z ∈ nominal t, ‖z‖ ≤ bound t)
  (pivots : ∀ t, ∀ z ∈ nominal t,
    ∀ B : S →L[ℝ] CriticalEmbedding.E (criticalDim n - n), ‖B-z‖ ≤ 2*r →
      (rankQBlockA (base t) B).IsInvertible)

include rp bounded pivots in
/-- Sum over the fixed chart list exactly once. The list may be empty.
No price depends on an actual point, a retained label or its kernel. -/
theorem taylor_registered_graph :
    ∃ graph : ℝ, 1 ≤ graph ∧
    ∀ t, ∀ z ∈ nominal t, ∀ B : Shape, ‖B-z‖ ≤ r → Surjective B →
      ∃ old : B.ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(nativeRegisteredPencilMatrix tensor (registered t)
          (fun l => rankQKernelGraph (base t) B (rows t l)) ξ).det| ≤
          graph*|(materialGridCenterMatrix tensor dual basis B old ξ).det| := by
  let list := fun t l => registered t l
  choose fee one paid using fun t =>
    history_registered_frame_price tensor dual basis (base t) (rows t) (nominal t)
      rp (bounded t) (pivots t) ‖list t‖
  have nn (t) : 0 ≤ fee t := zero_le_one.trans (one t)
  have total : 0 ≤ ∑ t, fee t := Finset.sum_nonneg (fun t _ => nn t)
  refine ⟨1 + ∑ t, fee t,le_add_of_nonneg_right total,?_⟩
  intro t z hz B close onto
  let old := taylorKernelRead tensor B onto
  have large : fee t ≤ 1 + ∑ a, fee a :=
    (Finset.single_le_sum (f:=fee) (fun i _ => nn i) (Finset.mem_univ t)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨old,?_⟩
  intro ξ
  exact (paid t z hz B close onto old (list t) (norm_le_pi_norm (list t)) ξ).trans
    (mul_le_mul_of_nonneg_right large (abs_nonneg _))

include rp bounded pivots in
/-- Use the purchased row at the room center, before any retention.
Both the pencil and the final isometry are evaluated at the retained
point itself. The order-zero purchase already controls the slope. -/
theorem taylor_registered_frames :
    ∃ graph : ℝ, 1 ≤ graph ∧
    ∀ (stage : ℕ) (rowFee : ℝ), 0 ≤ rowFee →
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
    ∀ u : Pos, (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 →
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
      {levels : ℕ} (family : Fin levels → PhysicalBand n M)
      {Bank : Fin levels → Type*} (slot : ∀ t, Fin (family t).count ↪ Bank t),
    let Key := Σ t, Bank t
    let idx := historyRetainedIndex family slot
    ∀ (F : M → Y) (σ : ℝ) (chart : Key → OpenPartialHomeomorph M X)
      (N : ∀ a, NormalMeanChart S (criticalDim n - n) F (chart a) σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (order : ℕ) (inverse : ℝ)
      (domain : Key → Set X) (center point : Key → X)
      (tag : Key → Tag) (shape : Key → Shape),
    let pencil := fun a => nativeRegisteredPencilMatrix tensor (registered (tag a))
      (fun l => rankQKernelGraph (base (tag a)) ((N a).row (point a)) (rows (tag a) l))
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128*(u:ℝ)) rowFee inverse ∧
      closedBall (center a) (8*(u:ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ j, let a := idx j
      point a ∈ closedBall (center a) (4*(u:ℝ)) ∧
      shape a ∈ nominal (tag a) ∧ ‖(N a).row (center a)-shape a‖ ≤ r/2) →
    ∀ j, let a := idx j
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph*|(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det| := by
  obtain ⟨graph,one,price⟩ := taylor_registered_graph tensor dual basis base rows registered
    nominal rp bound bounded pivots
  refine ⟨graph,one,?_⟩
  intro stage rowFee nn
  let e := blockExponent stage
  let K := rowFee*4*33/128
  have kn : 0 ≤ K := by unfold K; positivity
  have ep : 0 < e/2-e/640 := by linarith only [show 0 < e from blockExponent_pos stage]
  obtain ⟨positive,_,shrink⟩ := fixedSourceThreshold_spec kn ep (half_pos rp)
  refine ⟨⟨_,positive⟩,?_⟩
  intro h hp small u width M top charts smooth levels family Bank slot Key idx F σ chart
    N metric order inverse domain center point tag shape pencil table held j a
  have paid : rowFee*(4*(u:ℝ)) ≤ r/2 := by
    have gate := shrink h 1 hp small one_pos le_rfl 1 le_rfl K kn le_rfl
    rw [one_mul,pow_one] at gate
    rw [width]
    refine le_trans (le_of_eq ?_) gate
    unfold K e
    ring
  obtain ⟨hit,eligible,close⟩ := held j
  obtain ⟨_,bill,within,inside⟩ := table a
  have up := u.property
  let ball₀ := closedBall (center a) (8*(u:ℝ))
  have withinChart : ball₀ ⊆ (N a).domain := within.trans inside
  have first : point a ∈ ball₀ :=
    closedBall_subset_closedBall (by linarith only [up] : 4*(u:ℝ) ≤ 8*(u:ℝ)) hit
  have origin : center a ∈ ball₀ := mem_closedBall_self (by positivity)
  have low := (history_row_grades bill u (by linarith only [up]) (le_refl order) within).1
  have slope (z) (hz : z ∈ ball₀) : ‖fderiv ℝ (N a).row z‖ ≤ rowFee := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl z hz
  have movement := (convex_closedBall (center a) (8*(u:ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((N a).rowSmooth.contDiffAt
      ((N a).openDomain.mem_nhds (withinChart hz))).differentiableAt (by simp))
    slope origin first
  have step : ‖(N a).row (point a) - (N a).row (center a)‖ ≤ r/2 :=
    movement.trans ((mul_le_mul_of_nonneg_left
      (show ‖point a-center a‖ ≤ 4*(u:ℝ) by rw [← dist_eq_norm]; exact mem_closedBall.mp hit) nn).trans paid)
  have actual : ‖(N a).row (point a)-shape a‖ ≤ r := by
    have triangle := dist_triangle ((N a).row (point a)) ((N a).row (center a)) (shape a)
    simp only [dist_eq_norm] at triangle
    exact triangle.trans ((add_le_add step close).trans_eq (add_halves r))
  exact price (tag a) (shape a) eligible _ actual ((N a).onto _ (withinChart first))

#print axioms taylorKernelRead
#print axioms taylor_registered_graph
#print axioms taylor_registered_frames

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
