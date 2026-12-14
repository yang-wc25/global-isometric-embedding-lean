import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Endpoint.GaussianPrimaryKernel

/-! Nested masks on the very same physical receiving ball.  The
first mask covers the grid partition, and every later mask has
compact support in the owner coordinates of that ball. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

def receiverRadius (n : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt (n:ℝ)+1/2
  | j+1 => (receiverRadius n j + (Real.sqrt (n:ℝ)+1))/2

private theorem receiver_radii (n j : ℕ) :
    0 < receiverRadius n j ∧ receiverRadius n j < Real.sqrt (n:ℝ)+1 ∧
      receiverRadius n j < receiverRadius n (j+1) := by
  induction j with
  | zero =>
    simp only [receiverRadius]
    exact ⟨by positivity,by linarith,by linarith⟩
  | succ j ih =>
    have pos := ih.1.trans ih.2.2
    refine ⟨pos,?_,?_⟩
    · rw [receiverRadius]
      linarith only [ih.2.1]
    · simp only [receiverRadius]
      linarith only [ih.2.1]

def receiverBump (n j : ℕ) : ContDiffBump (0 : CriticalEmbedding.E n) :=
  ⟨receiverRadius n (2*j),receiverRadius n (2*j+1),
    (receiver_radii n _).1,(receiver_radii n _).2.2⟩

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  (e u : OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (c : CriticalEmbedding.E n) (b : Pos)

def receiverGate (j : ℕ) : CriticalEmbedding.E n → ℝ := by
  classical
  let O := u.target ∩ (u.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
  exact O.indicator (fun y ↦ receiverBump n j (GaussianPrimary.offset c b (e (u.symm y))))

theorem receiverGate_germ (j : ℕ) {z : CriticalEmbedding.E n}
    (hz : z ∈ u.target ∩ (u.symm : CriticalEmbedding.E n → M) ⁻¹' e.source) :
    receiverGate e u c b j =ᶠ[𝓝 z]
      fun y ↦ receiverBump n j (GaussianPrimary.offset c b (e (u.symm y))) := by
  filter_upwards [(u.isOpen_inter_preimage_symm e.open_source).mem_nhds hz] with y hy
  exact Set.indicator_of_mem hy
    (fun v ↦ receiverBump n j (GaussianPrimary.offset c b (e (u.symm v))))

private theorem receiverGate_norm {z : CriticalEmbedding.E n} {r : ℝ} :
    ‖GaussianPrimary.offset c b z‖ ≤ r ↔ z ∈ closedBall c (r*(b:ℝ)) := by
  change ‖(b:ℝ)⁻¹ • (z-c)‖ ≤ _ ↔ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.2),inv_mul_le_iff₀ b.2,
    mem_closedBall,dist_eq_norm,mul_comm r]

/-- The entire closed ball in the grid chart is covered by the owner.
In particular no extension of a native chart past its target is used. -/
theorem receiverGate_geometry
    (grid : e ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
    (owner : u ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M) :
    let W := closedBall c (materialGridRadius n b)
    let room := e.symm '' W
    let gate := receiverGate e u c b
    W ⊆ e.target → room ⊆ u.source →
    (∀ j, ContDiff ℝ ∞ (gate j)) ∧ (∀ j, HasCompactSupport (gate j)) ∧
      (∀ j, tsupport (gate j) ⊆ u '' room) ∧
      (∀ j, u.symm '' tsupport (gate j) ⊆ room) ∧
      ∀ j z, z ∈ tsupport (gate j) → gate (j+1) =ᶠ[𝓝 z] fun _ ↦ 1 := by
  classical
  intro W room gate target inside
  let O := u.target ∩ (u.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
  let row := fun y ↦ GaussianPrimary.offset c b (e (u.symm y))
  let R := fun j ↦ closedBall c (receiverRadius n (2*j+1)*(b:ℝ))
  have closed (j : ℕ) : R j ⊆ W := closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (receiver_radii n (2*j+1)).2.1.le b.2.le)
  have compact (j : ℕ) : IsCompact (u '' (e.symm '' R j)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono ((closed j).trans target))).image_of_continuousOn
      (u.continuousOn.mono ((Set.image_mono (closed j)).trans inside))
  have carried (j : ℕ) : tsupport (gate j) ⊆ u '' (e.symm '' R j) := by
    refine closure_minimal ?_ (compact j).isClosed
    intro z hz
    change receiverGate e u c b j z ≠ 0 at hz
    have live : z ∈ O := by
      by_contra out
      exact hz (Set.indicator_of_notMem out (fun v ↦ receiverBump n j (row v)))
    have active : receiverBump n j (row z) ≠ 0 :=
      fun gone ↦ hz ((receiverGate_germ e u c b j live).eq_of_nhds.trans gone)
    have raw := subset_tsupport (receiverBump n j : CriticalEmbedding.E n → ℝ) active
    rw [(receiverBump n j).tsupport_eq,mem_closedBall,dist_zero_right] at raw
    have position : e (u.symm z) ∈ R j := (receiverGate_norm c b).mp raw
    exact ⟨u.symm z,⟨e (u.symm z),position,e.left_inv live.2⟩,u.right_inv live.1⟩
  have bound (j : ℕ) : tsupport (gate j) ⊆ u '' room :=
    (carried j).trans (Set.image_mono (Set.image_mono (closed j)))
  have base : u '' room ⊆ O := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨u.map_source (inside hp),?_⟩
    rw [mem_preimage,u.left_inv (inside hp)]
    obtain ⟨y,hy,rfl⟩ := hp
    exact e.map_target (target hy)
  have smooth : ContDiffOn ℝ ∞ row O := by
    have tr : ContDiffOn ℝ ∞ ((e : M → CriticalEmbedding.E n) ∘
        (u.symm : CriticalEmbedding.E n → M)) O := maximalTransition_contDiffOn grid owner
    exact (tr.sub (contDiffOn_const (c:=c))).const_smul (b:ℝ)⁻¹
  have opened : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  refine ⟨?_,fun j ↦ (compact j).of_isClosed_subset (isClosed_tsupport _) (carried j),
    bound,?_,?_⟩
  · intro j
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hit : z ∈ tsupport (gate j)
    · have yes := base (bound j hit)
      have regular := ((receiverBump n j).contDiff.comp_contDiffOn smooth).contDiffAt
        (opened.mem_nhds yes)
      exact regular.congr_of_eventuallyEq (receiverGate_germ e u c b j yes)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hit)
  · rintro j _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp,rfl⟩ := bound j hz
    rwa [u.left_inv (inside hp)]
  · intro j z hz
    have yes := base (bound j hz)
    have raw : e (u.symm z) ∈ R j := by
      obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := carried j hz
      rw [u.left_inv (inside ⟨y,closed j hy,rfl⟩),e.right_inv (target (closed j hy))]
      exact hy
    have small : row z ∈ ball (0:CriticalEmbedding.E n) (receiverBump n (j+1)).rIn := by
      rw [mem_ball,dist_zero_right]
      change ‖row z‖ < receiverRadius n (2*(j+1))
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      exact ((receiverGate_norm c b).mpr raw).trans_lt (receiver_radii n _).2.2
    exact (receiverGate_germ e u c b (j+1) yes).trans
      (((receiverBump n (j+1)).eventuallyEq_one_of_mem_ball small).comp_tendsto
        (smooth.continuousOn.continuousAt (opened.mem_nhds yes)))

#print axioms receiverGate_germ
#print axioms receiverGate_geometry

end CriticalEmbedding.Convergence
end
