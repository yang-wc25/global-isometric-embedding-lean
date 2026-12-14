import CriticalEmbedding.Feedback.LayerOccupancy

/-! Count the live returned columns at the observation point, using
their own physical cutoff radius. The conversion from physical width
to grid spacing uses the same power twice. -/
noncomputable section
open Set Function Metric Filter
open scoped Classical Topology BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n stage sheets slots : ℕ} {J : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_return_count (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (r d : Pos) (mesh : (r:ℝ) = (d:ℝ)*h^par.β)
    {S : Finset (Fin n → ℤ)} (tag : J ↪ Fin sheets × ↥S × Fin slots)
    {first second : ℕ} (ns : sheets ≤ first) (nt : slots ≤ second)
    (x : X) (live : Finset J)
    (close : ∀ j ∈ live, ‖x-physicalLatticeSite (r:ℝ) (tag j).2.1.val‖ ≤
      (d:ℝ)*(2/h^par.β)) :
    (live.card:ℝ) ≤ (first:ℝ)*second*7^n*h^(-(2*(n:ℝ)*par.β)) := by
  let room := fun _ : J => ()
  let sheet := fun j => (tag j).1.val
  let slot := fun j => (tag j).2.2.val
  let index := fun j => (tag j).2.1.val
  have unique : Injective (fun j => (room j,sheet j,slot j,index j)) := by
    intro a b eq
    have f := congrArg (fun p : Unit × ℕ × ℕ × (Fin n → ℤ) => p.2.1) eq
    have s := congrArg (fun p : Unit × ℕ × ℕ × (Fin n → ℤ) => p.2.2.1) eq
    have t := congrArg (fun p : Unit × ℕ × ℕ × (Fin n → ℤ) => p.2.2.2) eq
    exact tag.injective (Prod.ext (Fin.ext f) (Prod.ext (Subtype.ext t) (Fin.ext s)))
  have space : (r:ℝ)*(2/h^(2*par.β)) = (d:ℝ)*(2/h^par.β) := by
    have bp := Real.rpow_pos_of_pos hp par.β
    rw [mesh,two_mul,Real.rpow_add hp]
    field_simp
  have localPrice (j : J) (hj : j ∈ live) (l : Fin n) :
      |(x-physicalLatticeSite (r:ℝ) (index j)) l| ≤ (r:ℝ)*(2/h^(2*par.β)) := by
    rw [space,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ l).trans (close j hj)
  have count := layer_mass_occupancy live ({()} : Finset Unit) room sheet slot index unique
    1 first second (by simp) (fun _ _ => by simp [room])
    (fun j _ => (tag j).1.isLt.trans_le ns) (fun j _ => (tag j).2.2.isLt.trans_le nt)
    (fun _ => x) r r le_rfl (R:=2) (β:=2*par.β) (B:=1) (by norm_num)
    hp unit (mul_nonneg (by norm_num) par.beta_pos.le) zero_le_one localPrice
    (fun _ => 1) (fun _ _ => by simp [r.property.ne'])
  rw [show -(n:ℝ)*(2*par.β) = -(2*(n:ℝ)*par.β) by ring] at count
  norm_num at count
  exact count

#print axioms owner_return_count

theorem owner_return_entry (par : PhysicalFeedbackParameters n stage)
    (first second : ℕ) (B : ℝ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
      h ≤ 1 ∧
      h^(blockExponent stage/2048) +
        ((first:ℝ)*second*7^n*h^(-(2*(n:ℝ)*par.β))) *
          (h^(-par.η)*(B*h^(blockExponent stage/1024))) ≤ h^(blockExponent stage/8192) := by
  let e := blockExponent stage
  let t := e/1024 - (2*(n:ℝ)*par.β+par.η)
  let fee := (first:ℝ)*second*7^n*B
  have det := par.determinant_loss
  unfold physicalFeedbackMargin at det
  have ep : 0 < e := blockExponent_pos _
  have gap : 0 < t-e/8192 := by
    unfold t e
    linarith only [det,blockExponent_pos stage]
  have vanish (a : ℝ) (ap : 0 < a) : Tendsto (fun h : ℝ => h^a) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow ap.ne'] using
      (Real.continuous_rpow_const ap.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have down : Tendsto (fun h : ℝ => h^(e/2048-e/8192) + fee*h^(t-e/8192)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (vanish (e/2048-e/8192) (by linarith only [ep])).add
      ((vanish _ gap).const_mul fee)
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp (down.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨⟨min 1 (g/2),lt_min one_pos (half_pos pg)⟩,?_⟩
  intro h hp room
  have charge : h^(e/2048-e/8192) + fee*h^(t-e/8192) ≤ 1 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (room.trans (min_le_right ..)).trans_lt (half_lt_self pg)
  have exactPower : h^t = h^(-(2*(n:ℝ)*par.β)) * (h^(-par.η)*h^(e/1024)) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    unfold t
    ring
  refine ⟨room.trans (min_le_left ..),?_⟩
  have bill := mul_le_of_le_one_left (Real.rpow_nonneg hp.le (e/8192)) charge
  rw [add_mul,mul_assoc fee,← Real.rpow_add hp,← Real.rpow_add hp,sub_add_cancel,
    sub_add_cancel,exactPower] at bill
  refine le_trans (le_of_eq ?_) bill
  unfold fee e
  ring

#print axioms owner_return_entry
end CriticalEmbedding.Feedback.PhysicalBand
