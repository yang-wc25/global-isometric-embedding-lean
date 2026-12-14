import CriticalEmbedding.Feedback.LayerFromRooms

/-! Only the product of the material window and the integral error
is used. Bounds inside a slightly larger compact set suffice for the
full chart, without any smoothness condition at infinity. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function Filter Metric Convergence Installation
open scoped Classical ContDiff Topology BigOperators
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {n : ℕ} {V B : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- The two signals need not have separate bounds. -/
theorem windowed_error_jet {J : ℕ} (d : Pos) (small : (d:ℝ) ≤ 1)
    (O K Z : Set X) (op : IsOpen O) (compact : IsCompact K)
    (cover : K ⊆ interior Z) (inside : Z ⊆ O)
    (read : V →L[ℝ] B) (f g : X → V) (cut : X → ℝ) {A C : ℝ}
    (mask : ForcingJet J d O O cut A)
    (off : ∀ z ∈ O, z ∉ K → cut z = 0)
    (regular : ∀ z ∈ Z, ContDiffAt ℝ ∞ (g-f) z)
    (cn : 0 ≤ C)
    (raw : ∀ z ∈ Z, ∀ j ≤ J, ‖iteratedFDeriv ℝ j (g-f) z‖ ≤ C) :
    ForcingJet J d O K
      ((fun z => cut z • read (f z)) - (fun z => cut z • read (g z)))
      ((2:ℝ)^J*A*(‖read‖*C)) := by
  let U := interior Z
  have uo : IsOpen U := isOpen_interior
  have us : U ⊆ O := interior_subset.trans inside
  have smooth : ContDiffOn ℝ ∞ (g-f) U :=
    fun z hz => (regular z (interior_subset hz)).contDiffWithinAt
  have localMask : ForcingJet J d U U cut A :=
    ⟨mask.smooth.mono us,(mask.smooth.mono us).of_le (by simp),mask.budget.2.1,
      fun j hj z hz => mask.budget.2.2 j hj z (us hz)⟩
  have jet : ForcingJet J d U U (g-f) C := by
    refine ⟨smooth,smooth.of_le (by simp),cn,?_⟩
    intro j hj z hz
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ d.property.le small)).trans (raw z (interior_subset hz) j hj)
  let signal := (fun z => cut z • read (f z)) - (fun z => cut z • read (g z))
  have measured : ForcingJet J d U U signal ((2:ℝ)^J*A*(‖read‖*C)) := by
    apply ForcingJet.congr uo Subset.rfl
      (ForcingJet.neg uo Subset.rfl (ForcingJet.product uo Subset.rfl localMask
        (ForcingJet.linear uo Subset.rfl read jet)))
    intro z _
    simp only [signal,Pi.sub_apply,Pi.neg_apply,Function.comp_apply,map_sub,smul_sub,neg_sub]
  have reg : ContDiffOn ℝ ∞ signal O := by
    intro z hz
    by_cases active : z ∈ K
    · exact (measured.smooth.contDiffAt (uo.mem_nhds (cover active))).contDiffWithinAt
    · have dead : signal =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [op.mem_nhds hz,compact.isClosed.isOpen_compl.mem_nhds active] with y hy away
        simp only [signal,Pi.sub_apply,off y hy away,zero_smul,sub_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq dead).contDiffWithinAt
  exact ⟨reg,reg.of_le (by simp),measured.budget.2.1,
    fun j hj z hz => measured.budget.2.2 j hj z (cover hz)⟩

#print axioms windowed_error_jet

end CriticalEmbedding.Feedback
