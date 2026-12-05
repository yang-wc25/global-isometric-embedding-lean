import CriticalEmbedding.NewBatch08.GuardedSqrt

/-!
# From a broad coordinate patch to a globally supported amplitude

The positive baseline of TeX 3049–3075 need only be regular on the open
patch containing the broad guard. The support results concern the canonical
root of the same signed intensity used in that patch.
-/

noncomputable section
set_option autoImplicit false
open Manifold Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch08

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ∞ω} {O : Set M} {ζ Q e : M → ℝ}

/-- Smoothness of the baseline is needed only on the given broad chart.
The formula uses its total representative, whose values outside that chart
are immaterial because the broad guard vanishes there locally. -/
theorem guardedSqrt_contMDiff_of_chart (hO : IsOpen O) (hguard : tsupport ζ ⊆ O)
    (hζ : ContMDiff I 𝓘(ℝ, ℝ) k ζ) (he : ContMDiff I 𝓘(ℝ, ℝ) k e)
    (hQ : ContMDiffOn I 𝓘(ℝ, ℝ) k Q O) (hζ₀ : ∀ x, 0 ≤ ζ x)
    (hQpos : ∀ x ∈ O, x ∉ tsupport e → 0 < Q x)
    (htpos : ∀ x ∈ tsupport e, 0 < guardedIntensity ζ Q e x) :
    ContMDiff I 𝓘(ℝ, ℝ) k (fun x => Real.sqrt (guardedIntensity ζ Q e x)) := by
  rw [← contMDiffOn_univ]
  exact guardedSqrt_contMDiffOn_of_localQ hζ.contMDiffOn he.contMDiffOn
    (fun x _ => hζ₀ x)
    (fun _ _ hz => (hQ.contMDiffAt (hO.mem_nhds (hguard hz))).contMDiffWithinAt)
    (fun x _ hz => hQpos x (hguard hz))
    (fun x _ => htpos x)

/-- A genuinely chart-local baseline, given on the open subtype. The
standard zero-default extension need not be smooth as a function on M.
The signed correction has support in the chart by its unit plateau, so
all input positivity conditions are tests on the given local data. -/
theorem guardedSqrt_contMDiff_of_openBaseline (U : TopologicalSpace.Opens M) (QO : U → ℝ)
    (hguard : tsupport ζ ⊆ (U : Set M)) (hplateau : ∀ x, e x ≠ 0 → ζ x = 1)
    (hζ : ContMDiff I 𝓘(ℝ, ℝ) k ζ) (he : ContMDiff I 𝓘(ℝ, ℝ) k e)
    (hQ : ContMDiff I 𝓘(ℝ, ℝ) k QO) (hζ₀ : ∀ x, 0 ≤ ζ x)
    (hQpos : ∀ x : U, (x : M) ∉ tsupport e → 0 < QO x)
    (htpos : ∀ x : U, (x : M) ∈ tsupport e → 0 < ζ x ^ 2 * QO x + e x) :
    ContMDiff I 𝓘(ℝ, ℝ) k (fun x => Real.sqrt
      (guardedIntensity ζ (Function.extend (Subtype.val : U → M) QO 0) e x)) := by
  let q := Function.extend (Subtype.val : U → M) QO 0
  have hqval (z : U) : q (z : M) = QO z := Subtype.val_injective.extend_apply QO 0 z
  have hqfun : (fun z : U => q (z : M)) = QO := funext hqval
  have hqreg : ContMDiffOn I 𝓘(ℝ, ℝ) k q (U : Set M) := by
    intro x hx
    have hin : ContMDiffAt I 𝓘(ℝ, ℝ) k (fun z : U => q (z : M)) (⟨x, hx⟩ : U) :=
      hqfun.symm ▸ hQ.contMDiffAt
    exact (contMDiffAt_subtype_iff.mp hin).contMDiffWithinAt
  have heguard : tsupport e ⊆ tsupport ζ := by
    apply closure_mono
    intro x hx
    exact (hplateau x hx).trans_ne one_ne_zero
  apply guardedSqrt_contMDiff_of_chart U.isOpen hguard hζ he hqreg hζ₀
  · intro x hx
    rw [show q x = QO ⟨x, hx⟩ from hqval ⟨x, hx⟩]
    exact hQpos ⟨x, hx⟩
  · intro x hx
    let z : U := ⟨x, hguard (heguard hx)⟩
    change 0 < ζ x ^ 2 * q x + e x
    rw [show q x = QO z from hqval z]
    exact htpos z hx

end Chart

variable {X : Type*} [TopologicalSpace X] {ζ Q e : X → ℝ}

/-- Two total representatives with the same values on the broad chart give
exactly the same global intensity and canonical amplitude. -/
theorem guardedIntensity_and_sqrt_congr_of_chart {O : Set X} {Q' : X → ℝ}
    (hguard : tsupport ζ ⊆ O) (hQ : O.EqOn Q Q') :
    guardedIntensity ζ Q e = guardedIntensity ζ Q' e ∧
      (fun x => Real.sqrt (guardedIntensity ζ Q e x)) =
        (fun x => Real.sqrt (guardedIntensity ζ Q' e x)) := by
  have h : guardedIntensity ζ Q e = guardedIntensity ζ Q' e := by
    funext x
    by_cases hx : x ∈ O
    · simp only [guardedIntensity, hQ hx]
    · have hz : ζ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hguard h))
      simp [guardedIntensity, hz]
  exact ⟨h, congrArg (fun T : X → ℝ => fun x => Real.sqrt (T x)) h⟩

/-- The canonical amplitude has no topological support beyond the broad
guard, regardless of the baseline outside that support. -/
theorem guardedSqrt_tsupport_subset_guard (hζ : ∀ x, 0 ≤ ζ x)
    (hplateau : ∀ x, e x ≠ 0 → ζ x = 1) :
    tsupport (fun x => Real.sqrt (guardedIntensity ζ Q e x)) ⊆ tsupport ζ := by
  have heq : (fun x => Real.sqrt (guardedIntensity ζ Q e x)) =
      ζ * (fun x => Real.sqrt (Q x + e x)) := by
    funext x
    exact guardedSqrt_eqOn_plateau (S := univ) (fun y _ => hζ y)
      (fun y _ => hplateau y) (mem_univ x)
  rw [heq]
  exact tsupport_mul_subset_left

/-- A compactly supported broad guard produces a compactly supported
canonical amplitude. -/
theorem guardedSqrt_hasCompactSupport (hζ : ∀ x, 0 ≤ ζ x)
    (hplateau : ∀ x, e x ≠ 0 → ζ x = 1) (hc : HasCompactSupport ζ) :
    HasCompactSupport (fun x => Real.sqrt (guardedIntensity ζ Q e x)) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (guardedSqrt_tsupport_subset_guard hζ hplateau)

/-- When the manuscript's two positive branches hold, every nonzero guard
point also has strictly positive amplitude. The closed supports are equal. -/
theorem guardedSqrt_tsupport_eq_guard (hζ : ∀ x, 0 ≤ ζ x)
    (hplateau : ∀ x, e x ≠ 0 → ζ x = 1)
    (hQpos : ∀ x ∈ tsupport ζ, x ∉ tsupport e → 0 < Q x)
    (htpos : ∀ x ∈ tsupport e, 0 < guardedIntensity ζ Q e x) :
    tsupport (fun x => Real.sqrt (guardedIntensity ζ Q e x)) = tsupport ζ := by
  apply Set.Subset.antisymm (guardedSqrt_tsupport_subset_guard hζ hplateau)
  apply closure_mono
  intro x hx
  change ζ x ≠ 0 at hx
  change Real.sqrt (guardedIntensity ζ Q e x) ≠ 0
  apply (Real.sqrt_pos.mpr ?_).ne'
  by_cases hxe : x ∈ tsupport e
  · exact htpos x hxe
  · rw [guardedIntensity, image_eq_zero_of_notMem_tsupport hxe, add_zero]
    exact mul_pos (sq_pos_of_ne_zero hx) (hQpos x (subset_tsupport ζ hx) hxe)

#print axioms guardedSqrt_contMDiff_of_openBaseline
#print axioms guardedIntensity_and_sqrt_congr_of_chart
#print axioms guardedSqrt_contMDiff_of_chart
#print axioms guardedSqrt_tsupport_subset_guard
#print axioms guardedSqrt_hasCompactSupport
#print axioms guardedSqrt_tsupport_eq_guard

end CriticalEmbedding.NewBatch08
