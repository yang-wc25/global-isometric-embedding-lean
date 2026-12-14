import CriticalEmbedding.Feedback.PhysicalHistoryRadius
import CriticalEmbedding.Feedback.PhysicalHistorySupport

/-! The order required at the original material purchase. The same
weighted jet is restricted to each pair of consecutive widths without
any price depending on the state or on the number of labelled sheets. -/

noncomputable section
open Set Filter Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Convergence CriticalEmbedding.Installation CriticalEmbedding.Feedback
set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def historyMaterialDepth (n q N : ℕ) (grade degree : Fin levels → ℕ) : ℕ :=
  Finset.univ.sup (fun t => max (grade t+q+n+1) (N+3) + degree t)

theorem history_material_depth (q N material : ℕ) (grade degree : Fin levels → ℕ) :
    historyMaterialDepth n q N grade degree ≤ material ↔
    ∀ t, max (grade t+q+n+1) (N+3) + degree t ≤ material ∧
      grade t+1+degree t ≤ material ∧ N+3+degree t ≤ material := by
  constructor
  · intro fit t
    have bound : max (grade t+q+n+1) (N+3) + degree t ≤ material :=
      (Finset.le_sup (f:=fun i => max (grade i+q+n+1) (N+3) + degree i)
        (Finset.mem_univ t)).trans fit
    exact ⟨bound,by omega,by omega⟩
  · intro all
    exact Finset.sup_le (fun t _ => (all t).1)

#print axioms historyMaterialDepth
#print axioms history_material_depth

theorem history_material_purchase (par : PhysicalFeedbackParameters n stage) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
      let e := blockExponent stage
      ∀ (u : Pos), (u:ℝ) = 33 * h^(e/2-e/640)/128 →
      ∀ (levels : ℕ), 0 < levels → ∀ (q N material : ℕ) (grade degree : Fin levels → ℕ),
      historyMaterialDepth n q N grade degree ≤ material →
      ∀ (t : Fin levels) (v d : Pos), (v:ℝ) = bandWidth par levels h t.val →
      (d:ℝ) = bandWidth par levels h (t.val+1) →
      let J := grade t
      let m := max (J+q+n+1) (N+3)
      h^par.β ∈ Ioc (0:ℝ) 1 ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ u ∧ (v:ℝ) ≤ 1 ∧
      (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) ∧ (d:ℝ)/h^par.β ≤ u ∧
      (m+degree t ≤ material) ∧ (J+1+degree t ≤ m+degree t) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (O Z : Set Model) (raw : Model → W) (C : ℝ),
        Z ⊆ O → WeightedJetBound material u O raw C →
        WeightedJetBound (m+degree t) v Z raw (max 1 C) := by
  obtain ⟨limit,run⟩ := scheduled_band_entry par
  refine ⟨limit,?_⟩
  intro h hp small low e u width size positive q N material grade degree fit t v d prior next J m
  have room := run h hp small low
  have before : (v:ℝ) ≤ Real.sqrt (h^e) :=
    prior.trans_le (band_range par positive hp small t.val t.isLt.le).2.2.1
  have thin : (d:ℝ) ≤ v := by
    rw [next,prior,(band_step par positive hp small t.val).2.2.2.2.2]
    exact mul_le_of_le_one_right (band_range par positive hp small t.val t.isLt.le).1.le
      (Real.rpow_le_one hp.le small (step_range par positive).1.le)
  have scaled : (v:ℝ) ≤ u := by
    rw [width]
    apply le_trans _ (room.2 v before).2
    exact (le_div_iff₀ room.1.1).mpr (mul_le_of_le_one_right v.property.le room.1.2)
  have unit : (v:ℝ) ≤ 1 :=
    before.trans (Real.sqrt_le_one.mpr (Real.rpow_le_one hp.le small (blockExponent_pos stage).le))
  have rank : m+degree t ≤ material :=
    ((history_material_depth q N material grade degree).mp fit t).1
  have continuous : J+1+degree t ≤ m+degree t := by unfold m; omega
  have flight := room.2 d (thin.trans before)
  refine ⟨room.1,thin,scaled,unit,flight.1.trans_eq width.symm,flight.2.trans_eq width.symm,
    rank,continuous,?_⟩
  intro W groupW space O Z raw C sub paid
  refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
  intro j hj z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le scaled j) (norm_nonneg _)).trans
    ((paid.2 j (hj.trans rank) z (sub hz)).trans (le_max_right _ _))

#print axioms history_material_purchase

end CriticalEmbedding.Endpoint.SpatialGaussianFamily
