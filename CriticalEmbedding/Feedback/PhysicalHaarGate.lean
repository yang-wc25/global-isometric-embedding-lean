import CriticalEmbedding.Feedback.PhysicalHistorySupport

/-! An angular gate paid at the original material width. Its germ is
constant at the entire compact closure of the active room. The larger
signed region and all the ground extensions can therefore use this one
gate, independently of the later table or sampled width. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Installation
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def assignedGateWidth (u : Pos) : Pos := ⟨3*(u:ℝ),mul_pos (by norm_num) u.property⟩

def assignedGate (c : Model) (u : Pos) : Model → ℝ :=
  flightWindow c (assignedGateWidth u)

theorem assigned_gate_price (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (c : Model) (u : Pos),
      WeightedJetBound J u univ (assignedGate c u) C := by
  obtain ⟨C,hC,paid⟩ := flight_window_price (n:=n) J
  refine ⟨C,hC,?_⟩
  intro c u
  refine ⟨hC,?_⟩
  intro k hk z hz
  have le : (u:ℝ) ≤ (assignedGateWidth u:ℝ) := by
    change (u:ℝ) ≤ 3*(u:ℝ)
    linarith only [u.property]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.property.le le k) (norm_nonneg _)).trans
    ((paid c (assignedGateWidth u)).2 k hk z hz)

theorem assigned_gate (c : Model) (u : Pos) (V : Set Model)
    (sub : V ⊆ ball c (32*(u:ℝ))) :
    ContDiff ℝ ∞ (assignedGate c u) ∧
    tsupport (assignedGate c u) ⊆ ball c (64*(u:ℝ)) ∧
    IsCompact (closure V) ∧
    (∀ z ∈ closure V, assignedGate c u =ᶠ[𝓝 z] fun _ => 1) ∧
    (∀ z ∈ V, assignedGate c u z = 1) ∧
    V ⊆ ball c (64*(u:ℝ)) := by
  have closed : closure V ⊆ closedBall c (32*(u:ℝ)) :=
    closure_minimal (sub.trans ball_subset_closedBall) isClosed_closedBall
  have width : (assignedGateWidth u:ℝ) = 3*(u:ℝ) := rfl
  have plateau (z : Model) (hz : z ∈ closure V) :
      assignedGate c u =ᶠ[𝓝 z] fun _ => 1 := by
    have front : z ∈ ball c (12*(assignedGateWidth u:ℝ)) :=
      closedBall_subset_ball (by rw [width]; linarith only [u.property]) (closed hz)
    filter_upwards [isOpen_ball.mem_nhds front] with x hx
    exact flight_window_one c (assignedGateWidth u) (ball_subset_closedBall hx)
  refine ⟨flight_window_smooth c (assignedGateWidth u),?_,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closed,plateau,
    fun z hz => (plateau z (subset_closure hz)).self_of_nhds,
    sub.trans (ball_subset_ball (by linarith only [u.property]))⟩
  rw [assignedGate,flight_window_support,width]
  exact closedBall_subset_ball (by linarith only [u.property])

#print axioms assignedGateWidth
#print axioms assignedGate
#print axioms assigned_gate_price
#print axioms assigned_gate

end CriticalEmbedding.Endpoint.SpatialGaussianFamily
