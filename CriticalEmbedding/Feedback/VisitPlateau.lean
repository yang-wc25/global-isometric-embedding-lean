import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Support

/-!
A cutoff which is one on its support inside the packet ball is constant
throughout that ball. Count the visits at the centre, before taking a
quadratic expression in the summed field.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace CriticalEmbedding.Feedback

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {c : X} {d ρ : ℝ}

theorem visitMask_eq_center {χ : X → ℝ} (hd : 0 < d) (hr : 0 < ρ)
    (smooth : Continuous χ)
    (plateau : ∀ y : X, c + d • y ∈ tsupport χ → ‖y‖ < ρ →
      χ =ᶠ[𝓝 (c + d • y)] fun _ => 1)
    {x : X} (hx : x ∈ ball c (d * ρ)) : χ x = χ c := by
  have image : MapsTo χ (ball c (d * ρ)) ({0, 1} : Set ℝ) := by
    intro z hz
    by_cases h : χ z = 0
    · simp [h]
    have hs : z ∈ tsupport χ := subset_tsupport _ h
    let y := d⁻¹ • (z - c)
    have write : c + d • y = z := by
      dsimp [y]
      rw [smul_inv_smul₀ hd.ne']
      abel
    have short : ‖y‖ < ρ := by
      rw [mem_ball, dist_eq_norm] at hz
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      exact (inv_mul_lt_iff₀ hd).mpr hz
    have one : χ (c + d • y) = 1 :=
      (plateau y (write.symm ▸ hs) short).eq_of_nhds
    rw [write] at one
    simp [one]
  exact isPreconnected_ball.constant_of_mapsTo
    ((Set.finite_singleton (1:ℝ)).insert 0).isDiscrete
    smooth.continuousOn image hx (mem_ball_self (mul_pos hd hr))

variable {I : Type*} [Fintype I]

/-- The unweighted visit mask is an integer on the whole open ball,
including when the fibre is empty. -/
theorem visitMask_count (χ : I → X → ℝ) (hd : 0 < d) (hr : 0 < ρ)
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i, ∀ y : X, c + d • y ∈ tsupport (χ i) → ‖y‖ < ρ →
      χ i =ᶠ[𝓝 (c + d • y)] fun _ => 1) :
    ∃ k : ℕ, k ≤ Fintype.card I ∧ (0 < k ↔ ∃ i, c ∈ tsupport (χ i)) ∧
      ∀ x ∈ ball c (d * ρ), (∑ i, χ i x) = (k : ℝ) := by
  classical
  let live := Finset.univ.filter fun i => c ∈ tsupport (χ i)
  have mem (i : I) : i ∈ live ↔ c ∈ tsupport (χ i) := by simp [live]
  refine ⟨live.card, Finset.card_le_univ _, ?_, ?_⟩
  · rw [Finset.card_pos]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (mem i).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (mem i).mpr hi⟩⟩
  intro x hx
  calc
    (∑ i, χ i x) = ∑ i, χ i c :=
      Finset.sum_congr rfl fun i _ => visitMask_eq_center hd hr (smooth i) (plateau i) hx
    _ = ∑ _i ∈ live, (1 : ℝ) := by
      dsimp [live]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : c ∈ tsupport (χ i)
        · rw [ite_eq_left h]
          simpa using (plateau i 0 (by simpa using h) (by simpa using hr)).eq_of_nhds
        · rw [ite_eq_right h]
          exact Classical.byContradiction fun no => h (subset_tsupport _ no)
    _ = (live.card : ℝ) := by simp

/-- The multiplier is fixed at the centre. In particular it never
differentiates a spatial partition when applied to an actual field. -/
def visitGain (χ : I → X → ℝ) (c : X) (target : ℝ) : ℝ :=
  target / (∑ i, χ i c)

theorem visitGain_spec (χ : I → X → ℝ) (hd : 0 < d) (hr : 0 < ρ)
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i, ∀ y : X, c + d • y ∈ tsupport (χ i) → ‖y‖ < ρ →
      χ i =ᶠ[𝓝 (c + d • y)] fun _ => 1)
    (target : ℝ) (hit : target ≠ 0 → ∃ i, c ∈ tsupport (χ i)) :
    |visitGain χ c target| ≤ |target| ∧
      ∀ x ∈ ball c (d * ρ), visitGain χ c target * (∑ i, χ i x) = target := by
  obtain ⟨k, _, positive, count⟩ := visitMask_count χ hd hr smooth plateau
  unfold visitGain
  rw [count c (mem_ball_self (mul_pos hd hr))]
  by_cases hz : target = 0
  · simp [hz]
  have hk : 0 < k := positive.mpr (hit hz)
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := zero_lt_one.trans_le hk'
  constructor
  · rw [abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) hk'
  · intro x hx
    rw [count x hx, div_mul_cancel₀ _ hp.ne']

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- After summing the actual visits, the remainder has precisely the
jets of the sum of the individual remainders, at every order. -/
theorem visitGain_remainder_jet (χ : I → X → ℝ) (hd : 0 < d) (hr : 0 < ρ)
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i, ∀ y : X, c + d • y ∈ tsupport (χ i) → ‖y‖ < ρ →
      χ i =ᶠ[𝓝 (c + d • y)] fun _ => 1)
    (target : ℝ) (hit : target ≠ 0 → ∃ i, c ∈ tsupport (χ i))
    (f : X → V) (u r : I → X → V) (Ω : Set X)
    (value : ∀ i, ∀ y ∈ Ω, u i y = χ i y • f y + r i y)
    {x : X} (hx : x ∈ ball c (d * ρ)) (inside : Ω ∈ 𝓝 x) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => visitGain χ c target • (∑ i, u i y) - target • f y) x =
      iteratedFDeriv ℝ k (fun y => visitGain χ c target • (∑ i, r i y)) x := by
  have h :
      (fun y => visitGain χ c target • (∑ i, u i y) - target • f y) =ᶠ[𝓝 x]
        (fun y => visitGain χ c target • (∑ i, r i y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx, inside] with y hy hy'
    simp only [value _ y hy', Finset.sum_add_distrib, ← Finset.sum_smul,
      smul_add, smul_smul, (visitGain_spec χ hd hr smooth plateau target hit).2 y hy,
      add_sub_cancel_left]
  exact (h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds

#print axioms visitMask_eq_center
#print axioms visitMask_count
#print axioms visitGain_spec
#print axioms visitGain_remainder_jet

end CriticalEmbedding.Feedback
