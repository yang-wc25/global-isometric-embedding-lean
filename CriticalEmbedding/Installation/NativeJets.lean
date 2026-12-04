import CriticalEmbedding.Installation.NativeResidual
import Initialization.Geometry.CenteredRescaling
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Derivatives of the installed native position

The coordinate radius dilates each input of a positive-order derivative.
The outer normalization cancels one factor. For a fixed smooth global map,
compact subsets of a genuine inverse-chart domain give constants before
the choice of center and radius.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact positive-order derivative, including the outer inverse radius and
the subtraction of the fixed base point. Smoothness is local at the physical
evaluation point. -/
theorem iteratedFDeriv_nativePosition_succ (f : X → V) (c : X)
    (s : {r : ℝ // 0 < r}) (j : ℕ) (y : X)
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f (c + (s : ℝ) • y)) :
    iteratedFDeriv ℝ (j + 1) (nativePosition f c s) y =
      (s : ℝ) ^ j • iteratedFDeriv ℝ (j + 1) f (c + (s : ℝ) • y) := by
  let g := fun z => f z - f c
  have ha : ContDiffAt ℝ (j + 1 : ℕ) (fun z : X => c + (s : ℝ) • z) y :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have hdiff : ContDiffAt ℝ (j + 1 : ℕ) g (c + (s : ℝ) • y) :=
    hf.sub (contDiffAt_const (c := f c))
  have hg : ContDiffAt ℝ (j + 1 : ℕ) (fun z => g (c + (s : ℝ) • z)) y :=
    ContDiffAt.fun_comp (g := g) (f := fun z : X => c + (s : ℝ) • z) y hdiff ha
  have hcenter : iteratedFDeriv ℝ (j + 1) g (c + (s : ℝ) • y) =
      iteratedFDeriv ℝ (j + 1) f (c + (s : ℝ) • y) := by
    change iteratedFDeriv ℝ (j + 1) (f - fun _ => f c) _ = _
    rw [iteratedFDeriv_sub_apply hf contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp
  have hscale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    g c (inv_ne_zero s.property.ne') (j + 1) y
  simp only [inv_inv] at hscale
  change iteratedFDeriv ℝ (j + 1) (fun z => (s : ℝ)⁻¹ • g (c + (s : ℝ) • z)) y = _
  rw [iteratedFDeriv_const_smul_apply' hg, hscale, hcenter, smul_smul, pow_succ']
  rw [← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]

/-- Transfer a physical oscillation bound and weighted positive-order
derivative bounds to the installed native map, with its zeroth order included. -/
theorem weightedJetBound_nativePosition (f : X → V) (c : X)
    (s r : {a : ℝ // 0 < a}) (U : Set X) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ y ∈ U, ContDiffAt ℝ k f (c + (s : ℝ) • y))
    (hzero : ∀ y ∈ U, ‖f (c + (s : ℝ) • y) - f c‖ ≤ (s : ℝ) * B)
    (hpos : ∀ j, j + 1 ≤ k → ∀ y ∈ U,
      ((r : ℝ) ^ (j + 1) * (s : ℝ) ^ j) *
        ‖iteratedFDeriv ℝ (j + 1) f (c + (s : ℝ) • y)‖ ≤ B) :
    WeightedJetBound k r U (nativePosition f c s) B := by
  refine ⟨hB, ?_⟩
  intro m hm y hy
  cases m with
  | zero =>
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, nativePosition, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s.property)]
    calc
      _ ≤ (s : ℝ)⁻¹ * ((s : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (hzero y hy) (inv_nonneg.mpr s.property.le)
      _ = B := by rw [← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]
  | succ j =>
    rw [iteratedFDeriv_nativePosition_succ f c s j y ((hf y hy).of_le (by exact_mod_cast hm)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.property.le _), ← mul_assoc]
    exact hpos j hm y hy

section Chart

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Each fixed compact part of a genuine chart has constants independent of
the center and radius at every positive order. Order two gains one radius,
and order three gains its square. -/
theorem exists_native_chart_jet_bounds
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hKe : K ⊆ e.target) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (c : E n) (s : {a : ℝ // 0 < a}) (j : ℕ) (y : E n),
        c + (s : ℝ) • y ∈ K →
        ‖iteratedFDeriv ℝ (j + 1) (nativePosition (F ∘ (e.symm : E n → M)) c s) y‖ ≤
          (s : ℝ) ^ j * C (j + 1) := by
  let f := F ∘ (e.symm : E n → M)
  have hchart (z : E n) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ f z :=
    ((hF (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
  obtain ⟨C, hC, hb⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK e.open_target hKe f (fun z hz => (hchart z hz).contDiffWithinAt)
  refine ⟨C, hC, ?_⟩
  intro c s j y hy
  change ‖iteratedFDeriv ℝ (j + 1) (nativePosition f c s) y‖ ≤ _
  rw [iteratedFDeriv_nativePosition_succ f c s j y ((hchart _ (hKe hy)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.property.le _)]
  exact mul_le_mul_of_nonneg_left (hb (j + 1) _ hy) (pow_nonneg s.property.le _)

/-- On a fixed compact convex portion of the inverse chart the finite-order
weighted budget can be chosen before the center and both radii. The actual
first derivative controls centered position by the mean value inequality.
The radii enter only through upper bounds on the native and physical weights. -/
theorem exists_weightedJetBound_native_chart
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hconv : Convex ℝ K) (hKe : K ⊆ e.target)
    (k : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : E n), c ∈ K → ∀ (s r : {a : ℝ // 0 < a}),
      (r : ℝ) ≤ 1 → (r : ℝ) * (s : ℝ) ≤ 1 →
      ∀ U : Set (E n), (∀ y ∈ U, ‖y‖ ≤ R) → (∀ y ∈ U, c + (s : ℝ) • y ∈ K) →
        WeightedJetBound k r U (nativePosition (F ∘ (e.symm : E n → M)) c s) B := by
  let f := F ∘ (e.symm : E n → M)
  have hchart (z : E n) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ f z :=
    ((hF (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
  obtain ⟨C, hC, hb⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK e.open_target hKe f (fun z hz => (hchart z hz).contDiffWithinAt)
  let D := ∑ i ∈ Finset.range (k + 1), C i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hC i)
  have hB : 0 ≤ max (C 1 * R) D := hD.trans (le_max_right _ _)
  refine ⟨_, hB, ?_⟩
  intro c hc s r hr hrs U hR hU
  apply weightedJetBound_nativePosition f c s r U k _ hB
  · exact fun y hy => (hchart _ (hKe (hU y hy))).of_le (by simp)
  · intro y hy
    have hdiff (x : E n) (hx : x ∈ K) : DifferentiableAt ℝ f x :=
      (hchart x (hKe hx)).differentiableAt (by simp)
    have hfirst (x : E n) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ C 1 := by
      simpa only [norm_iteratedFDeriv_one] using hb 1 x hx
    have hm := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfirst hc (hU y hy)
    calc
      _ ≤ C 1 * ‖c + (s : ℝ) • y - c‖ := hm
      _ = (s : ℝ) * (C 1 * ‖y‖) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos s.property]
        ring
      _ ≤ (s : ℝ) * max (C 1 * R) D := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hR y hy) (hC 1)).trans (le_max_left _ _)) s.property.le
  · intro j hj y hy
    have hcoef : (r : ℝ) ^ (j + 1) * (s : ℝ) ^ j ≤ 1 := by
      calc
        _ = (r : ℝ) * ((r : ℝ) * (s : ℝ)) ^ j := by rw [mul_pow, pow_succ', mul_assoc]
        _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (mul_nonneg r.property.le s.property.le) hrs) r.property.le
        _ ≤ 1 := by simpa only [mul_one] using hr
    have hbudget : C (j + 1) ≤ D := Finset.single_le_sum (fun i _ => hC i)
      (Finset.mem_range.mpr (by omega : j + 1 < k + 1))
    calc
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ ≤ C (j + 1) := by simpa only [one_mul] using hb (j + 1) _ (hU y hy)
      _ ≤ max (C 1 * R) D := hbudget.trans (le_max_right _ _)

end Chart
end CriticalEmbedding.Installation

#print axioms CriticalEmbedding.Installation.iteratedFDeriv_nativePosition_succ
#print axioms CriticalEmbedding.Installation.weightedJetBound_nativePosition
#print axioms CriticalEmbedding.Installation.exists_native_chart_jet_bounds

#print axioms CriticalEmbedding.Installation.exists_weightedJetBound_native_chart
