import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Directional witnesses for nonzero real analytic germs

The diagonal Taylor coefficients recover the value throughout a neighborhood.
Consequently a germ which is nonzero on every neighborhood has a finite-order
directional witness. The line is the actual affine line through the mark.
-/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- Some diagonal derivative of a nonzero analytic germ is nonzero. -/
theorem exists_ne_zero_diagonal_iteratedFDeriv
    (hf : AnalyticAt ℝ f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ a : ℕ, ∃ e : E, iteratedFDeriv ℝ a f x (fun _ => e) ≠ 0 := by
  by_contra! h
  obtain ⟨p, r, hp⟩ := hf
  apply hn
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  have hcoeff (a : ℕ) : p a (fun _ => y - x) = 0 := by
    have hfac := hp.factorial_smul (y - x) a
    rw [h a (y - x), nsmul_eq_mul] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr a.factorial_ne_zero)
  exact (show HasSum (fun _ : ℕ => (0 : ℝ)) (f y) by simpa only [hcoeff] using hy).unique hasSum_zero

/-- The diagonal Fréchet derivative agrees with the ordinary derivative of the
restriction to the affine line. Only analyticity at the single mark is needed. -/
theorem iteratedDeriv_affineLine_eq_diagonal (hf : AnalyticAt ℝ f x) (a : ℕ) (e : E) :
    iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 =
      iteratedFDeriv ℝ a f x (fun _ => e) := by
  obtain ⟨p, r, hp⟩ := hf
  let u := ContinuousLinearMap.toSpanSingleton ℝ e
  have hg : HasFPowerSeriesOnBall (fun z => f (x + z)) p (u 0) r := by
    simpa [add_comm] using hp.comp_sub (-x)
  have hline := hg.compContinuousLinearMap.factorial_smul (1 : ℝ) a
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul e a]
  simpa [u, Function.comp_def, FormalMultilinearSeries.compContinuousLinearMap,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using hline.symm

/-- The direction can be chosen to have unit norm. Order zero is allowed
when the function is already nonzero at the mark. -/
theorem exists_unit_direction_iteratedDeriv_ne_zero [Nontrivial E]
    (hf : AnalyticAt ℝ f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ (a : ℕ) (e : E), ‖e‖ = 1 ∧ iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 ≠ 0 := by
  obtain ⟨a, v, hv⟩ := exists_ne_zero_diagonal_iteratedFDeriv hf hn
  cases a with
  | zero =>
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    refine ⟨0, ‖u‖⁻¹ • u, norm_smul_inv_norm hu, ?_⟩
    simpa using hv
  | succ a =>
    have hne : v ≠ 0 := by
      rintro rfl
      apply hv
      exact (iteratedFDeriv ℝ (a + 1) f x).map_coord_zero 0 rfl
    refine ⟨a + 1, ‖v‖⁻¹ • v, norm_smul_inv_norm hne, ?_⟩
    rw [iteratedDeriv_affineLine_eq_diagonal hf]
    have hscale := (iteratedFDeriv ℝ (a + 1) f x).map_smul_univ
      (fun _ => ‖v‖⁻¹) (fun _ => v)
    rw [hscale]
    simp [hv, hne]

/-- On the chosen unit ray, all derivatives below the first nonzero order
vanish. This supplies the jet needed for the radial normalization rule. -/
theorem exists_unit_direction_first_nonzero_order [Nontrivial E]
    (hf : AnalyticAt ℝ f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ (a : ℕ) (e : E), ‖e‖ = 1 ∧
      (∀ j < a, iteratedDeriv j (fun t : ℝ => f (x + t • e)) 0 = 0) ∧
      iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 ≠ 0 := by
  classical
  obtain ⟨k, e, he, hk⟩ := exists_unit_direction_iteratedDeriv_ne_zero hf hn
  have hex : ∃ i : ℕ, iteratedDeriv i (fun t : ℝ => f (x + t • e)) 0 ≠ 0 := ⟨k, hk⟩
  refine ⟨Nat.find hex, e, he, ?_, Nat.find_spec hex⟩
  intro j hj
  exact not_not.mp (Nat.find_min hex hj)

/-- A nonzero analytic germ has a positive floor for a fixed, unit
direction and a fixed finite order throughout a neighborhood of its mark. -/
theorem exists_unit_direction_first_order_local_floor [Nontrivial E]
    (hf : AnalyticAt ℝ f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ (a : ℕ) (e : E) (c : ℝ), ‖e‖ = 1 ∧ 0 < c ∧
      (∀ j < a, iteratedDeriv j (fun t : ℝ => f (x + t • e)) 0 = 0) ∧
      iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, c ≤ |iteratedDeriv a (fun t : ℝ => f (y + t • e)) 0| := by
  obtain ⟨a, e, he, hlow, hnz⟩ := exists_unit_direction_first_nonzero_order hf hn
  have hdiag := hnz
  rw [iteratedDeriv_affineLine_eq_diagonal hf] at hdiag
  let g := fun y => iteratedFDeriv ℝ a f y (fun _ => e)
  have hg : ContinuousAt g x := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin a => E) ℝ (fun _ => e)).continuous.continuousAt.comp
      ((hf.contDiffAt (n := ((a + 1 : ℕ) : ℕ∞ω))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self a)).continuousAt
  have hpos : 0 < |g x| := abs_pos.mpr hdiag
  obtain ⟨c, hc, hcx⟩ := exists_between hpos
  refine ⟨a, e, c, he, hc, hlow, hnz, ?_⟩
  filter_upwards [hg.abs.eventually (lt_mem_nhds hcx), hf.eventually_analyticAt] with y hy hay
  rw [iteratedDeriv_affineLine_eq_diagonal hay]
  exact hy.le

/-- The fixed unit direction has a positive derivative floor on a neighborhood. -/
theorem exists_unit_direction_local_derivative_floor [Nontrivial E]
    (hf : AnalyticAt ℝ f x) (hn : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ (a : ℕ) (e : E) (c : ℝ), ‖e‖ = 1 ∧ 0 < c ∧
      ∀ᶠ y in 𝓝 x, c ≤ |iteratedDeriv a (fun t : ℝ => f (y + t • e)) 0| := by
  obtain ⟨a, e, c, he, hc, _, _, hfloor⟩ := exists_unit_direction_first_order_local_floor hf hn
  exact ⟨a, e, c, he, hc, hfloor⟩

end CriticalEmbedding.NewBatch07.Sublevel
