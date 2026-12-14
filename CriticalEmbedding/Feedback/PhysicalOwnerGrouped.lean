import CriticalEmbedding.Feedback.PhysicalOwnerLabels
import CriticalEmbedding.Feedback.PhysicalOwnerLattice
import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! Group the live angular columns at each original physical site.
The ambient sum is unchanged. Both the projection estimate and the
absolute lattice price apply to these very same grouped columns. -/

noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n k stage sheets slots : ℕ} {J : Type*} [Fintype J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E k
local notation "Pos" => {s : ℝ // 0 < s}

def ownerSiteSum {S : Finset (Fin n → ℤ)} (tag : J ↪ Fin sheets × ↥S × Fin slots)
    (v : J → Y) (i : ↥S) : Y :=
  ∑ j, if (tag j).2.1 = i then v j else 0

theorem owner_grouped_columns {S : Finset (Fin n → ℤ)}
    (tag : J ↪ Fin sheets × ↥S × Fin slots) (v : J → Y)
    (A : ↥S → Submodule ℝ Y) (normal : ∀ j, v j ∈ A (tag j).2.1)
    {first second : ℕ} (ns : sheets ≤ first) (nt : slots ≤ second)
    (t : ℝ) (nn : 0 ≤ t) (f : ↥S → ℝ) (fn : ∀ i, 0 ≤ f i)
    (bound : ∀ j, t*‖v j‖ ≤ f (tag j).2.1) :
    (∑ i, ownerSiteSum tag v i) = (∑ j, v j) ∧
    ∀ i, ownerSiteSum tag v i ∈ A i ∧
      t*‖ownerSiteSum tag v i‖ ≤ (first:ℝ)*second*f i := by
  constructor
  · unfold ownerSiteSum
    rw [Finset.sum_comm]
    simp
  intro i
  let row := fun j => if (tag j).2.1 = i then v j else 0
  constructor
  · refine Submodule.sum_mem _ fun j _ => ?_
    by_cases same : (tag j).2.1 = i
    · rw [if_pos same,← same]
      exact normal j
    · rw [if_neg same]
      exact (A i).zero_mem
  have cost (j : J) :
      t*‖row j‖ ≤ (if (tag j).2.1 = i then f i else 0) := by
    by_cases same : (tag j).2.1 = i
    · simpa only [row,if_pos same,same,if_true] using bound j
    · simp only [row,if_neg same,norm_zero,mul_zero,le_refl]
  have pay := owner_room_weight ns nt tag (fun j => t*‖row j‖)
    (fun l => if l = i then f i else 0) (fun l => by split <;> simp [fn]) cost
  refine (mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ row) nn).trans ?_
  rw [Finset.mul_sum]
  simpa using pay

#print axioms ownerSiteSum
#print axioms owner_grouped_columns

theorem owner_grouped_projection (par : PhysicalFeedbackParameters n stage) {c : ℝ} (hc : 0 < c)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (r d : Pos) (mesh : (r:ℝ) = (d:ℝ)*h^par.β) (x : X)
    {S : Finset (Fin n → ℤ)} (tag : J ↪ Fin sheets × ↥S × Fin slots) (v : J → Y)
    (A : ↥S → Submodule ℝ Y) (K : Submodule ℝ Y)
    (normal : ∀ j, v j ∈ A (tag j).2.1)
    {first second : ℕ} (ns : sheets ≤ first) (nt : slots ≤ second)
    {B ε : ℝ} (nn : 0 ≤ B) (en : 0 ≤ ε)
    (gap : ∀ i, ‖(A i).starProjection - K.starProjection‖ ≤ ε)
    (bound : ∀ j, h^par.η*‖v j‖ ≤
      B*Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) (tag j).2.1.val)‖^2)) :
    let a := ∑ i, ‖ownerSiteSum tag v i‖
    let y := ∑ j, v j
    0 ≤ a ∧ h^(par.η+(n:ℝ)*par.β)*a ≤
      ((first:ℝ)*second*B)*(exists_original_gaussian_grid_mass n c hc).choose ∧
      ‖y-K.starProjection y‖ ≤ 2*ε*a := by
  intro a y
  let decay := fun i : ↥S =>
    Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i.val)‖^2)
  have grouped := owner_grouped_columns tag v A normal ns nt _ (Real.rpow_nonneg hp.le par.η)
    (fun i => B*decay i) (fun i => mul_nonneg nn (Real.exp_pos _).le) bound
  refine ⟨Finset.sum_nonneg (fun i _ => norm_nonneg _),?_,?_⟩
  · refine owner_lattice_weight par hc hp small r d mesh x S (ownerSiteSum tag v)
      (by positivity) fun i => ?_
    rw [mul_assoc ((first:ℝ)*second)]
    exact (grouped.2 i).2
  · unfold y
    rw [← grouped.1]
    refine owner_projection_sum K A (ownerSiteSum tag v) (fun i => ‖ownerSiteSum tag v i‖)
      en gap (fun i => (grouped.2 i).1) (fun i => ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

#print axioms owner_grouped_projection
end CriticalEmbedding.Feedback.PhysicalBand
