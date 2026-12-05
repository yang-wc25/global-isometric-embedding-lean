import CriticalEmbedding.SignedPencils.P04.SmoothImplicitPatch
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Smooth dependence of the unique time at which a scalar family hits its target. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch06

private theorem vertical_isInvertible_of_deriv_ne_zero
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × ℝ → ℝ} {p : P} {u : ℝ} (hG : DifferentiableAt ℝ G (p, u))
    (hd : deriv (fun s => G (p, s)) u ≠ 0) :
    (fderiv ℝ G (p, u) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
  let d := deriv (fun s => G (p, s)) u
  have hchain : HasFDerivAt (fun s => G (p, s))
      (fderiv ℝ G (p, u) ∘L ContinuousLinearMap.inr ℝ P ℝ) u :=
    hG.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) p u)
  have hvertical : fderiv ℝ G (p, u) ∘L ContinuousLinearMap.inr ℝ P ℝ =
      d • ContinuousLinearMap.id ℝ ℝ := by
    rw [← hchain.fderiv]
    refine ContinuousLinearMap.ext fun s => ?_
    rw [fderiv_eq_smul_deriv]
    exact mul_comm s d
  rw [hvertical]
  have hd' : d ≠ 0 := hd
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  all_goals
    refine ContinuousLinearMap.ext fun s => ?_
    simp [smul_smul, hd']

/-- On the open parameter set, the bracketed time inherits smoothness from the
equation at the hit. The residual estimate gives continuity of this very time
and retains its inverse bound on the entire closed interval. -/
theorem exists_contDiffOn_bracket_time_of_residual
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (f : P × ℝ → ℝ) {O : Set P} (hO : IsOpen O) (L R α μ : ℝ) (hμ : 0 < μ)
    (hwin : ∀ p ∈ O, ∃ u ∈ Set.Ioo L R, f (p,u) = α ∧
      (∀ s ∈ Set.Icc L R, |s-u| ≤ |f (p,s)-α| / μ) ∧
      ContDiffAt ℝ ∞ f (p,u) ∧ deriv (fun s => f (p,s)) u ≠ 0) :
    ∃ τ : P → ℝ, ContDiffOn ℝ ∞ τ O ∧ ∀ p ∈ O,
      τ p ∈ Set.Ioo L R ∧ f (p,τ p) = α ∧
      (∀ s ∈ Set.Icc L R, f (p,s) = α ↔ s = τ p) ∧
      ∀ s ∈ Set.Icc L R, |s-τ p| ≤ |f (p,s)-α| / μ := by
  classical
  let τ (p : P) := if hp : p ∈ O then (hwin p hp).choose else 0
  have hτ (p : P) (hp : p ∈ O) :
      τ p ∈ Ioo L R ∧ f (p, τ p) = α ∧
        (∀ s ∈ Icc L R, |s - τ p| ≤ |f (p, s) - α| / μ) ∧
        ContDiffAt ℝ ∞ f (p, τ p) ∧ deriv (fun s => f (p, s)) (τ p) ≠ 0 := by
    simpa only [τ, dite_eq_left hp] using (hwin p hp).choose_spec
  refine ⟨τ, hO.contDiffOn_iff.mpr ?_, ?_⟩
  · intro p hp
    obtain ⟨ht, hhit, _, hf, hd⟩ := hτ p hp
    have hslice : ContinuousAt (fun v : P => (v, τ p)) p :=
      continuousAt_id.prodMk continuousAt_const
    have hfTime : ContinuousAt (fun v : P => f (v, τ p)) p :=
      hf.continuousAt.comp (f := fun v : P => (v, τ p)) hslice
    have hbound : ContinuousAt (fun v : P => |f (v, τ p) - α| / μ) p :=
      (hfTime.sub continuousAt_const).abs.div continuousAt_const hμ.ne'
    have hlim : Tendsto (fun v : P => |f (v, τ p) - α| / μ) (𝓝 p) (𝓝 0) := by
      simpa only [hhit, sub_self, abs_zero, zero_div] using hbound.tendsto
    have hcont : ContinuousAt τ p := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [hO.mem_nhds hp] with v hv
      rw [Real.dist_eq, abs_sub_comm (τ v) (τ p)]
      exact (hτ v hv).2.2.1 (τ p) (Ioo_subset_Icc_self ht)
    let G (y : P × ℝ) := f y - α
    have hG : ContDiffAt ℝ ∞ G (p, τ p) := hf.sub contDiffAt_const
    apply CriticalEmbedding.SignedPencils.P04.smoothAt_implicit_branch G τ p hG hcont
    · apply vertical_isInvertible_of_deriv_ne_zero (hG.differentiableAt (by simp))
      simpa only [G, deriv_sub_const] using hd
    · filter_upwards [hO.mem_nhds hp] with v hv
      exact sub_eq_zero.mpr (hτ v hv).2.1
  · intro p hp
    obtain ⟨ht, hhit, hres, _, _⟩ := hτ p hp
    refine ⟨ht, hhit, ?_, hres⟩
    intro s hs
    constructor
    · intro heq
      have hzero : |s - τ p| ≤ 0 := by
        simpa only [heq, sub_self, abs_zero, zero_div] using hres s hs
      exact sub_eq_zero.mp (abs_eq_zero.mp (hzero.antisymm (abs_nonneg _)))
    · rintro rfl
      exact hhit

end CriticalEmbedding.NewBatch06
