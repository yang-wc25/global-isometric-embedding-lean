import CriticalEmbedding.Feedback.PhysicalFullDepthSeed
import CriticalEmbedding.Feedback.PhysicalFullProfileOrder

/-! The spatial loss must be chosen even before the anchor family is
known. Once the simultaneous spectral dimension and power are fixed,
the parameter selects one stencil order. The table receives its
entire extra material request before its own truncation is chosen. -/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def physicalTableLoss (n stage m old : ℕ) : ℕ :=
  max old (physicalFullDepthLoss n stage m)

/-- The reserved second rate is already large enough, so buying the
full-depth loss preserves the whole book, including its determinant. -/
theorem physical_table_full_seed (n stage m old : ℕ) (seed : NativeGridSeedCosts)
    (loss : (seed.mean 1).loss = (physicalTableLoss n stage m old : ℝ≥0)) :
    physicalFullDepthSeed n stage m seed = seed := by
  have enough : (physicalFullDepthLoss n stage m : ℝ≥0) ≤ (seed.mean 1).loss := by
    rw [loss,physicalTableLoss]
    exact_mod_cast (le_max_right old (physicalFullDepthLoss n stage m))
  have same : (fun i => if i = (1 : Fin 2) then
      { seed.mean i with loss := max (seed.mean i).loss (physicalFullDepthLoss n stage m : ℝ≥0) }
      else seed.mean i) = seed.mean := by
    funext i
    by_cases h : i = 1
    · subst i
      rw [if_pos rfl,max_eq_left enough] <;> rfl
    · rw [if_neg h]
  unfold physicalFullDepthSeed
  rw [same] <;> rfl

variable {n stage : ℕ}

def physicalTableRequest (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (m : ℕ) : ℕ :=
  let depth := (refinement_depth stage).choose
  let span := nativeGridFeedbackDepth n stage
  let N := quarticFeedbackBase m span (0 : Fin 2).castSucc
  let moment := (stencil_order par (refinement_depth stage).choose_spec.1).choose
  selectedMaterialOrder request par N moment (fun _ : Fin depth => moment) (span-520) + 1

/-- The table producer adds its own derivative cost to this request.
Any selected truncation works without recalculating a single angle. -/
theorem physical_table_orders (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (m : ℕ) :
    let depth := (refinement_depth stage).choose
    let span := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackBase m span (0 : Fin 2).castSucc
    let full := quarticFeedbackOrder m span
    let moment := (stencil_order par (refinement_depth stage).choose_spec.1).choose
    let degree := fun _ : Fin depth => moment
    let grade := selectedMaterialGrade request par N moment degree
    let p := physicalTableRequest request par m
    span-520 < p ∧ grade 0 < p ∧
    ∀ overhead material : ℕ, overhead+p ≤ material →
      overhead+(span-520)+1 ≤ material ∧
      grade 0+1 ≤ material ∧ historyMaterialDepth n moment N (fun t => grade t.succ) degree + 1 ≤ material ∧
      full+2 ≤ material ∧
      (∀ i : Fin 3, quarticFeedbackSourceOrder m span i+2 ≤ material) ∧
      ∀ t : Fin depth, ∀ j : ℕ,
        let profile := historyProfileOrder request (historyProfileMoments par)
          (8*(grade t.succ+1)+1) (2*span+1+1-j)
        full+1 ≤ profile ∧ 4*(full+1)+1 ≤ profile ∧ profile+1 ≤ material := by
  intro depth span N full moment degree grade p
  let top := selectedMaterialOrder request par N moment degree (span-520)
  have selected := selected_material_orders request par N moment degree (span-520)
  have old : span-520 ≤ top := selected.2.1
  have first : grade 0 ≤ top := selected.2.2.1
  have count := physical_full_profile_orders request par m moment (span-520) degree
    (refinement_depth stage).choose_spec.1
  refine ⟨old.trans_lt (Nat.lt_succ_self _),first.trans_lt (Nat.lt_succ_self _),?_⟩
  intro overhead material bound
  have fit : top+1 ≤ material := (Nat.le_add_left p overhead).trans bound
  have cap : top ≤ material := (Nat.le_succ _).trans fit
  have prior : overhead+(span-520)+1 ≤ material := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Nat.add_le_add_right old 1) overhead).trans bound
  refine ⟨prior,(Nat.add_le_add_right first 1).trans fit,
    (Nat.add_le_add_right selected.2.2.2.2.1 1).trans fit,
    count.1.trans cap,fun i => (count.2.1 i).trans cap,?_⟩
  intro t j profile
  exact ⟨(count.2.2 t j).1,(count.2.2 t j).2.1,(count.2.2 t j).2.2.trans cap⟩

#print axioms physicalTableLoss
#print axioms physical_table_full_seed
#print axioms physicalTableRequest
#print axioms physical_table_orders
end CriticalEmbedding.Feedback.PhysicalBand
