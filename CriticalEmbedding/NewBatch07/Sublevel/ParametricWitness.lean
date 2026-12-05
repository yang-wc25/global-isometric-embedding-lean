import CriticalEmbedding.NewBatch07.Sublevel.AngularWitness
import CriticalEmbedding.NewBatch07.Sublevel.CompactWitnessCover
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Finite angular derivative tests for smooth parameter families

The parameter is held fixed when taking angular derivatives. Joint finite
smoothness nevertheless makes each such reading continuous as both the
parameter and the angular mark vary. On a compact guard a nonzero analytic
angular germ at each mark then gives a single finite menu of unit directions
and orders, with one positive floor.
-/

open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- On an open smooth host, differentiating the actual affine line agrees
with evaluating the full derivative on repeated copies of its direction. -/
theorem iteratedDeriv_affineLine_eq_diagonal_of_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℕ} {U : Set X} {f : X → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ a f U) {x : X} (hx : x ∈ U) (v : X) :
    iteratedDeriv a (fun t : ℝ => f (x + t • v)) 0 =
      iteratedFDeriv ℝ a f x (fun _ => v) := by
  let V := (fun w : X => x + w) ⁻¹' U
  let g := fun w : X => f (x + w)
  let l := ContinuousLinearMap.toSpanSingleton ℝ v
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ a g V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hpre : IsOpen (l ⁻¹' V) := hV.preimage l.continuous
  have h0 : l 0 ∈ V := by simpa [V, l] using hx
  have hcomp := l.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hpre.uniqueDiffOn
    h0 (i := a) le_rfl
  rw [iteratedFDerivWithin_of_isOpen a hpre (show (0 : ℝ) ∈ l ⁻¹' V from h0),
    iteratedFDerivWithin_of_isOpen a hV h0] at hcomp
  have happ := congrArg (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ) ℝ =>
    p (fun _ => 1)) hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [g, l, Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] using happ

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P × E → ℝ} {U K : Set (P × E)}

/-- Joint `C^a` on the open host makes the actual order-`a` derivative in a
fixed angular direction jointly continuous. The parameter component of the
direction is zero. -/
theorem continuousOn_angular_iteratedDeriv_of_contDiffOn {a : ℕ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ a f U) (e : E) :
    ContinuousOn (fun z : P × E => iteratedDeriv a (fun t : ℝ => f (z.1, z.2 + t • e)) 0) U := by
  let v : P × E := (0, e)
  let evalV := ContinuousMultilinearMap.apply ℝ (fun _ : Fin a => P × E) ℝ (fun _ => v)
  have hcont := evalV.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (m := a) le_rfl hU.uniqueDiffOn)
  apply hcont.congr
  rintro ⟨p, x⟩ hx
  change iteratedDeriv a (fun t : ℝ => f (p, x + t • e)) 0 =
    iteratedFDerivWithin ℝ a f U (p, x) (fun _ => v)
  rw [iteratedFDerivWithin_of_isOpen a hU hx]
  have hline (t : ℝ) : (p, x) + t • v = (p, x + t • e) := by
    ext <;> simp [v]
  simpa only [hline] using iteratedDeriv_affineLine_eq_diagonal_of_contDiffOn hU hf hx v

/-- A jointly smooth family admits one finite angular menu on a compact guard
where all angular slices have nonzero analytic germs. The hypotheses allow
arbitrary smooth dependence on the parameter. -/
theorem exists_finite_unit_angular_menu_of_smooth_family [Nontrivial E]
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    (ha : ∀ z ∈ K, AnalyticAt ℝ (fun y => f (z.1, y)) z.2)
    (hn : ∀ z ∈ K, ¬ ∀ᶠ y in 𝓝 z.2, f (z.1, y) = 0) :
    ∃ (s : Finset (ℕ × {e : E // ‖e‖ = 1})) (A : ℕ) (c : ℝ), 0 < c ∧
      (∀ j ∈ s, j.1 ≤ A) ∧
      (∀ j : ℕ × {e : E // ‖e‖ = 1}, IsOpen (U ∩ {z |
        c < |iteratedDeriv j.1 (fun t : ℝ => f (z.1, z.2 + t • (j.2 : E))) 0|})) ∧
      K ⊆ ⋃ j ∈ s, U ∩ {z |
        c < |iteratedDeriv j.1 (fun t : ℝ => f (z.1, z.2 + t • (j.2 : E))) 0|} := by
  let ray (e : {e : E // ‖e‖ = 1}) (z : P × E) (t : ℝ) := f (z.1, z.2 + t • (e : E))
  apply exists_finite_angular_order_menu hK (fun _ => U) ray (fun _ => hU)
  · intro j
    exact continuousOn_angular_iteratedDeriv_of_contDiffOn hU (hf.of_le (by simp)) (j.2 : E)
  · intro z hz
    obtain ⟨a, e, he, hne⟩ := exists_unit_direction_iteratedDeriv_ne_zero (ha z hz) (hn z hz)
    exact ⟨(a, ⟨e, he⟩), hKU hz, hne⟩

end CriticalEmbedding.NewBatch07.Sublevel
