import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Support

/-!
# Canonical square root of a guarded intensity

The intensity at TeX 3049–3075 has a broad nonnegative guard, a positive
baseline and a signed inner correction. On the correction's closed support
its actual value stays positive. At a shoulder, including a zero of the
broad guard, its exact square root agrees locally with a smooth product.
-/

noncomputable section
set_option autoImplicit false
open Manifold Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch08

variable {X : Type*}

/-- The baseline may include the constant factor `C` of the manuscript. -/
def guardedIntensity (ζ Q e : X → ℝ) (x : X) : ℝ :=
  ζ x ^ 2 * Q x + e x

/-- The signed correction can be put inside the guard square when
its nonzero values occur on the unit plateau. -/
theorem guardedIntensity_eqOn_plateau {S : Set X} {ζ Q e : X → ℝ}
    (hplateau : ∀ x ∈ S, e x ≠ 0 → ζ x = 1) :
    S.EqOn (guardedIntensity ζ Q e) (fun x => ζ x ^ 2 * (Q x + e x)) := by
  intro x hx
  by_cases he : e x = 0
  · simp [guardedIntensity, he]
  · simp [guardedIntensity, hplateau x hx he]

/-- The canonical real square root across a unit plateau and a nonnegative
shoulder. The equality is valid even at a zero of the guard. -/
theorem guardedSqrt_eqOn_plateau {S : Set X} {ζ Q e : X → ℝ}
    (hζ : ∀ x ∈ S, 0 ≤ ζ x) (hplateau : ∀ x ∈ S, e x ≠ 0 → ζ x = 1) :
    S.EqOn (fun x => Real.sqrt (guardedIntensity ζ Q e x))
      (fun x => ζ x * Real.sqrt (Q x + e x)) := by
  intro x hx
  change Real.sqrt (guardedIntensity ζ Q e x) = _
  rw [guardedIntensity_eqOn_plateau hplateau hx, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hζ x hx)]

section Support

variable [TopologicalSpace X] {S : Set X} {ζ Q e : X → ℝ}

/-- On the shoulder the entire signed correction vanishes locally.
Only nonnegativity of the guard on the observation set is needed. -/
theorem guardedSqrt_eventuallyEq_shoulder {x : X} (hζ : ∀ y ∈ S, 0 ≤ ζ y)
    (hx : x ∉ tsupport e) :
    (fun y => Real.sqrt (guardedIntensity ζ Q e y)) =ᶠ[𝓝[S] x]
      (fun y => ζ y * Real.sqrt (Q y)) := by
  have he : e =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hey hy
  change e y = 0 at hey
  simp only [guardedIntensity, hey, add_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hζ y hy)]

/-- Recovery does not require a sign on the baseline outside the closed guard
support. At such a point the guard vanishes, so only the inner correction
can contribute to the intensity. -/
theorem guardedSqrt_recoverOn_of_localQ
    (hQ : ∀ x ∈ S, x ∈ tsupport ζ → x ∉ tsupport e → 0 < Q x)
    (ht : ∀ x ∈ S, x ∈ tsupport e → 0 < guardedIntensity ζ Q e x) :
    ∀ x ∈ S, 0 ≤ Real.sqrt (guardedIntensity ζ Q e x) ∧
      Real.sqrt (guardedIntensity ζ Q e x) ^ 2 = guardedIntensity ζ Q e x := by
  intro x hx
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt ?_⟩
  by_cases he : x ∈ tsupport e
  · exact (ht x hx he).le
  · rw [guardedIntensity, image_eq_zero_of_notMem_tsupport he, add_zero]
    by_cases hz : x ∈ tsupport ζ
    · exact mul_nonneg (sq_nonneg _) (hQ x hx hz he).le
    · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The root is nonnegative and its square recovers the actual guarded
intensity, including points where both that intensity and its guard vanish. -/
theorem guardedSqrt_recoverOn (hQ : ∀ x ∈ S, x ∉ tsupport e → 0 < Q x)
    (ht : ∀ x ∈ S, x ∈ tsupport e → 0 < guardedIntensity ζ Q e x) :
    ∀ x ∈ S, 0 ≤ Real.sqrt (guardedIntensity ζ Q e x) ∧
      Real.sqrt (guardedIntensity ζ Q e x) ^ 2 = guardedIntensity ζ Q e x :=
  guardedSqrt_recoverOn_of_localQ (fun x hx _ => hQ x hx) ht

end Support

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ∞ω} {S : Set M} {ζ Q e : M → ℝ}

/-- A chart baseline needs regularity only at the closed guard support and
may take arbitrary values elsewhere. On that support the smoothness germ
is taken within the whole observation set, including at its boundary. -/
theorem guardedSqrt_contMDiffOn_of_localQ
    (hζ : ContMDiffOn I 𝓘(ℝ, ℝ) k ζ S) (he : ContMDiffOn I 𝓘(ℝ, ℝ) k e S)
    (hζ₀ : ∀ x ∈ S, 0 ≤ ζ x)
    (hQlocal : ∀ x ∈ S, x ∈ tsupport ζ → ContMDiffWithinAt I 𝓘(ℝ, ℝ) k Q S x)
    (hQpos : ∀ x ∈ S, x ∈ tsupport ζ → x ∉ tsupport e → 0 < Q x)
    (htpos : ∀ x ∈ S, x ∈ tsupport e → 0 < guardedIntensity ζ Q e x) :
    ContMDiffOn I 𝓘(ℝ, ℝ) k (fun x => Real.sqrt (guardedIntensity ζ Q e x)) S := by
  intro x hx
  by_cases hz : x ∈ tsupport ζ
  · by_cases hxE : x ∈ tsupport e
    · have hbase : ContMDiffWithinAt I 𝓘(ℝ, ℝ) k (guardedIntensity ζ Q e) S x :=
        (((hζ x hx).pow 2).mul (hQlocal x hx hz)).add (he x hx)
      exact (Real.contDiffAt_sqrt (htpos x hx hxE).ne').comp_contMDiffWithinAt hbase
    · have hroot : ContMDiffWithinAt I 𝓘(ℝ, ℝ) k (fun y => Real.sqrt (Q y)) S x :=
        (Real.contDiffAt_sqrt (hQpos x hx hz hxE).ne').comp_contMDiffWithinAt (hQlocal x hx hz)
      exact ((hζ x hx).mul hroot).congr_of_eventuallyEq_of_mem
        (guardedSqrt_eventuallyEq_shoulder hζ₀ hxE) hx
  · have hguard : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have hsame : guardedIntensity ζ Q e =ᶠ[𝓝[S] x] e := by
      filter_upwards [hguard.filter_mono nhdsWithin_le_nhds] with y hy
      change ζ y = 0 at hy
      simp [guardedIntensity, hy]
    by_cases hxE : x ∈ tsupport e
    · have hbase := (he x hx).congr_of_eventuallyEq_of_mem hsame hx
      exact (Real.contDiffAt_sqrt (htpos x hx hxE).ne').comp_contMDiffWithinAt hbase
    · have hezero : e =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxE
      apply (contMDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [hsame, hezero.filter_mono nhdsWithin_le_nhds] with y hy hye
      change e y = 0 at hye
      rw [hy, hye, Real.sqrt_zero]

/-- Finite-order or smooth canonical square root on any subset of a real
manifold with corners. Positivity of the complete intensity is checked only
on the closed support of the signed correction. -/
theorem guardedSqrt_contMDiffOn
    (hζ : ContMDiffOn I 𝓘(ℝ, ℝ) k ζ S) (hQ : ContMDiffOn I 𝓘(ℝ, ℝ) k Q S)
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) k e S) (hζ₀ : ∀ x ∈ S, 0 ≤ ζ x)
    (hQpos : ∀ x ∈ S, x ∉ tsupport e → 0 < Q x)
    (htpos : ∀ x ∈ S, x ∈ tsupport e → 0 < guardedIntensity ζ Q e x) :
    ContMDiffOn I 𝓘(ℝ, ℝ) k (fun x => Real.sqrt (guardedIntensity ζ Q e x)) S :=
  guardedSqrt_contMDiffOn_of_localQ hζ he hζ₀ (fun x hx _ => hQ x hx)
    (fun x hx _ => hQpos x hx) htpos

#print axioms guardedSqrt_recoverOn_of_localQ
#print axioms guardedSqrt_contMDiffOn_of_localQ
#print axioms guardedIntensity_eqOn_plateau
#print axioms guardedSqrt_eqOn_plateau
#print axioms guardedSqrt_eventuallyEq_shoulder
#print axioms guardedSqrt_recoverOn
#print axioms guardedSqrt_contMDiffOn

end CriticalEmbedding.NewBatch08
