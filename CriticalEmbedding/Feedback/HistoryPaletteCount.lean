import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection

/-! # One palette bound for all cells through a point

An open palette can contain more letters than the mask itself.
Use the positive gap between the geometric flight and the purchased
count exponent. This also pays for the variation of the cell chart.
-/

noncomputable section
open Set Function Metric Manifold
open scoped BigOperators Classical NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Endpoint Installation
variable {n stage N levels : ℕ} {L Room Test : Type*}
  [Fintype L] [Fintype Room] [Fintype Test]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_palette_count
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (owner : Room → L) (center : Room → X) (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w:ℝ))).card ≤ overlap)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ)
    (hs : ∀ i, sheets i ≤ maxSheet) (ha : ∀ i, slots i ≤ maxSlot)
    (step : Fin levels → Pos) {h δ : ℝ} (hp : 0 < h) (unit : h ≤ 1) (dp : 0 ≤ δ)
    (ix : Fin N ↪ (Σ t, HistoryLayerLabels K compact sheets slots (step t)))
    (origin : L → X) (active : Finset (Fin N)) :
    let room := fun i => (ix i).2.1
    let point := fun i => physicalLatticeSite (step (ix i).1:ℝ) (ix i).2.2.2.1.val
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    let count := samplingGridCountRate n ((levels*roomCap)*maxSheet*maxSlot) 2 dv power
    (∀ i ∈ active, dist (center (room i)) (origin (owner (room i))) ≤ 17*(w:ℝ) ∧
      ‖origin (owner (room i))-point i‖ ≤ (step (ix i).1:ℝ)*(2*h^(-(2:ℝ)*(par.β+par.η)))) →
    count.Pays h δ (par.β+par.η) 0 (active.card:ℝ) := by
  intro room point roomCap count located
  obtain ⟨kept,size,present⟩ := history_room_cover owner center w overlap bound origin
  let tag := fun i => ((ix i).1,room i)
  let sheet := fun i => (ix i).2.2.1.val
  let angle := fun i => (ix i).2.2.2.2.val
  let index := fun i => -(ix i).2.2.2.1.val
  let code := fun a : (Σ t, HistoryLayerLabels K compact sheets slots (step t)) =>
    ((a.1,a.2.1),a.2.2.1.val,a.2.2.2.2.val,-a.2.2.2.1.val)
  have inj : Injective code := by
    rintro ⟨t,i,a,j,b⟩ ⟨v,k,x,y,z⟩ eqn
    have same : t = v := congrArg (fun p => p.1.1) eqn
    subst v
    have equal : i = k := congrArg (fun p => p.1.2) eqn
    subst k
    have col : a = x := Fin.ext (congrArg (fun p => p.2.1) eqn)
    have slot : b = z := Fin.ext (congrArg (fun p => p.2.2.1) eqn)
    have mesh : j = y := Subtype.ext (neg_injective (congrArg (fun p => p.2.2.2) eqn))
    subst x; subst z; subst y; rfl
  have unique : Injective (fun i => (tag i,sheet i,angle i,index i)) := inj.comp ix.injective
  let used := (Finset.univ : Finset (Fin levels)) ×ˢ kept
  have card : used.card ≤ levels*roomCap := by
    unfold used
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ size
  have live (i) (hi : i ∈ active) : tag i ∈ used := by
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,present _ (located i hi).1⟩
  let rad := 2*h^(-(2:ℝ)*(par.β+par.η))
  have rn : 0 ≤ rad := by unfold rad; positivity
  let coord := fun p : Fin levels × Room => fun k : Fin n =>
    ((step p.1:ℝ)⁻¹ • (origin (owner p.2)-(0:X))) k
  apply samplingGridCountRate_pays n _ 2 dv power active hp unit dp (add_nonneg par.beta_pos.le par.eta_pos.le)
  refine (registered_site_count active used tag sheet angle index unique
    (levels*roomCap) maxSheet maxSlot card live
    (fun i _ => (ix i).2.2.1.isLt.trans_le (hs _))
    (fun i _ => (ix i).2.2.2.2.isLt.trans_le (ha _)) coord rn ?_).trans ?_
  · intro i hi
    apply primaryGrid_coordinate_bound (0:X) (origin (owner (room i))) (step (ix i).1) (index i)
    intro k
    rw [← show point i = Convergence.Smoothing.nativeGridCenter (0:X) (step (ix i).1) (index i)
      from physicalLatticeSite_original _ _]
    exact (PiLp.norm_apply_le _ _).trans (located i hi).2
  · change _ ≤ _ * (2*rad+5)^n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n)
      (Nat.cast_nonneg _)

#print axioms history_palette_count

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
