import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Convex directional tests for smoothing an injective bundle map

For a fixed injective map `A`, strict positivity of `inner (A v) (T v)`
on every nonzero vector defines a convex set of injective candidates `T`.
In a finite source model, compactness of its unit sphere makes these tests
hold uniformly on a base neighborhood when a continuous candidate agrees
with `A` at the center. The target can be a nontrivial Riemannian bundle.

This file supplies local and pointwise steps, not a global smooth selector.
-/

noncomputable section
open Bundle Filter Set
open scoped Topology

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

section Pointwise

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The convex constraints are on the actual forward operator in its fiber. -/
def positivePairingSet (A : F →L[ℝ] V) : Set (F →L[ℝ] V) :=
  {T | ∀ v, v ≠ 0 → 0 < inner ℝ (A v) (T v)}

theorem convex_positivePairingSet (A : F →L[ℝ] V) :
    Convex ℝ (positivePairingSet A) := by
  intro T hT R hR a b ha hb hab v hv
  have ht := hT v hv
  have hr := hR v hv
  change 0 < inner ℝ (A v) (a • T v + b • R v)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases hapos : 0 < a
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos ht) (mul_nonneg hb hr.le)
  · have hbpos : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha ht.le) (mul_pos hbpos hr)

theorem self_mem_positivePairingSet (A : F →L[ℝ] V) (hA : Function.Injective A) :
    A ∈ positivePairingSet A := by
  intro v hv
  have hn : A v ≠ 0 := fun h => hv (hA (h.trans (map_zero A).symm))
  simpa only [real_inner_self_eq_norm_sq] using pow_pos (norm_pos_iff.mpr hn) 2

theorem injective_of_mem_positivePairingSet (A T : F →L[ℝ] V)
    (hT : T ∈ positivePairingSet A) : Function.Injective T := by
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective T.toLinearMap)
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change T v = 0 at hv
  by_contra hn
  have h := hT v hn
  rw [hv, inner_zero_right] at h
  exact lt_irrefl _ h

end Pointwise

section LocalUniformity

variable {B X F S : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace S E)] [FiberBundle S E] [VectorBundle ℝ S E]
  [IsContinuousRiemannianBundle S E]

/-- Joint evaluation continuity and agreement at one point give a single
neighborhood where every nonzero source direction has positive pairing.
The compact sphere belongs to the fixed source model, not a trivialization
of the target. The statement also covers the zero-dimensional source. -/
theorem eventually_mem_positivePairingSet_of_eq (f : B → X)
    (A T : (b : B) → F →L[ℝ] E (f b))
    (hA : Continuous (fun z : B × F => TotalSpace.mk' S (f z.1) (A z.1 z.2)))
    (hT : Continuous (fun z : B × F => TotalSpace.mk' S (f z.1) (T z.1 z.2)))
    (b₀ : B) (hinj : Function.Injective (A b₀)) (heq : T b₀ = A b₀) :
    ∀ᶠ b in 𝓝 b₀, T b ∈ positivePairingSet (A b) := by
  let Sphere := Metric.sphere (0 : F) 1
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : F) 1)
  have htest : Continuous (fun z : B × Sphere =>
      inner ℝ (A z.1 (z.2 : F)) (T z.1 (z.2 : F))) :=
    (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inner_bundle
      (hT.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hpositive (s : Sphere) : 0 < inner ℝ (A b₀ (s : F)) (T b₀ (s : F)) := by
    rw [heq]
    apply self_mem_positivePairingSet (A b₀) hinj
    intro hz
    have hs : ‖(s : F)‖ = 1 := by
      simpa only [Sphere, Metric.mem_sphere, dist_zero_right] using s.property
    simp [hz] at hs
  have hcompact : ∀ᶠ b in 𝓝 b₀,
      ∀ s ∈ (univ : Set Sphere), 0 < inner ℝ (A b (s : F)) (T b (s : F)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro s _
    exact (isOpen_lt continuous_const htest).mem_nhds (hpositive s)
  filter_upwards [hcompact] with b hb
  intro v hv
  have hunit : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  let s : Sphere := ⟨(‖v‖⁻¹ : ℝ) • v, by
    simpa only [Sphere, Metric.mem_sphere, dist_zero_right] using hunit⟩
  have h := hb s (mem_univ s)
  change 0 < inner ℝ (A b ((‖v‖⁻¹ : ℝ) • v)) (T b ((‖v‖⁻¹ : ℝ) • v)) at h
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact (mul_pos_iff_of_pos_left hn).mp ((mul_pos_iff_of_pos_left hn).mp h)

end LocalUniformity

#print axioms positivePairingSet
#print axioms convex_positivePairingSet
#print axioms self_mem_positivePairingSet
#print axioms injective_of_mem_positivePairingSet
#print axioms eventually_mem_positivePairingSet_of_eq

end CriticalEmbedding.NewBatch05
