import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! Extend strict signs from the actual active set. A fixed gap on the
active set survives on its closure, and continuity furnishes a signed
open collar with its own smooth cutoff. The quantitative gap and every
reader price are needed only on the original active set. -/

noncomputable section
open Set Filter Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
local notation "Model" => CriticalEmbedding.E n

theorem signed_window_extension (O Z : Set Model) (op : IsOpen O)
    (inside : closure Z ⊆ O)
    (v : Model → L → Model) (reg : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) O)
    (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ z ∈ Z, ∀ u : Model, ‖u‖ = 1 → ∃ i, δ ≤ inner ℝ (v z i) u) :
    ∃ U : Set Model, IsOpen U ∧ closure Z ⊆ U ∧ U ⊆ O ∧
      (∀ z ∈ U, ∀ u : Model, u ≠ 0 → ∃ i, 0 < inner ℝ (v z i) u) ∧
      ∃ cut : Model → ℝ, ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ U ∧
        ∀ z ∈ closure Z, cut z = 1 := by
  have positive (z : Model) (hz : z ∈ closure Z) (u : Model) (hu : u ≠ 0) :
      ∃ i, 0 < inner ℝ (v z i) u := by
    have h : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let e := ‖u‖⁻¹ • u
    have unit : ‖e‖ = 1 := by
      simp [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
    by_contra! non
    have small : {x | ∀ i, inner ℝ (v x i) e < δ} ∈ 𝓝 z := by
      apply Filter.eventually_all.mpr
      intro i
      have c : ContinuousAt (fun x => inner ℝ (v x i) e) z :=
        ((reg i).continuousOn.continuousAt (op.mem_nhds (inside hz))).inner continuousAt_const
      have atz : inner ℝ (v z i) e < δ := by
        rw [show e = ‖u‖⁻¹ • u from rfl,real_inner_smul_right]
        exact (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le (non i)).trans_lt hd
      exact c.tendsto (Iio_mem_nhds atz)
    obtain ⟨x,hx,inZ⟩ := (mem_closure_iff_nhds.mp hz) _ small
    obtain ⟨i,hi⟩ := gap x inZ e unit
    exact (not_lt_of_ge hi) (hx i)
  let U := {z ∈ O | ∀ u : Model, u ≠ 0 → ∃ i, 0 < inner ℝ (v z i) u}
  have signedOpen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W,ow,here,sub,_,_,_,_,sign⟩ :=
      exists_nativeMean_signed_window O op v reg z hz.1 hz.2
    exact Filter.mem_of_superset (ow.mem_nhds here) fun x hx => ⟨sub hx,sign x hx⟩
  have fits : closure Z ⊆ U := fun z hz => ⟨inside hz,positive z hz⟩
  obtain ⟨V,ov,warm,live⟩ := normal_exists_closure_subset isClosed_closure signedOpen fits
  obtain ⟨cut,smooth,_,support,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) ov isClosed_closure warm
  refine ⟨U,signedOpen,fits,fun _ hz => hz.1,fun _ hz => hz.2,cut,smooth,?_,
    fun z hz => (one z).mp hz⟩
  rw [tsupport,support]
  exact live

#print axioms signed_window_extension

end CriticalEmbedding.Endpoint.SpatialGaussianFamily
