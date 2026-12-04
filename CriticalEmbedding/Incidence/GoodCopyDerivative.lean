import CriticalEmbedding.Incidence.GoodCopyPartition
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Vanishing of donor-strength derivatives on the assigned copy

At manuscript lines 705–711 the donor strength is constant on the open
buffer containing the closed support of its assigned coefficient. Its
differential therefore gives zero in the product rule, including at the
boundary of that support.
-/

set_option autoImplicit false

open Set Function
open scoped Topology Manifold

namespace CriticalEmbedding.Incidence

variable {ι E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set M} {U : ι → Set M}

/-- At every point in the closed support of the assigned piece, the actual
donor strength has zero manifold differential. -/
theorem copy_strength_mvfderiv_zero_on_tsupport
    (χ : SmoothPartitionOfUnity ι I M s) (hχ : χ.IsSubordinate U)
    (g : M → F) (strength : ι → M → ℝ) (C : ℝ)
    (hopen : ∀ i, IsOpen (U i)) (hplateau : ∀ i y, y ∈ U i → strength i y = C)
    (i : ι) {x : M} (hx : x ∈ tsupport (fun y => χ i y • g y)) :
    mvfderiv I (strength i) x = 0 := by
  have hbuffer : x ∈ U i := hχ i (tsupport_smul_subset_left (χ i) g hx)
  have hlocal : strength i =ᶠ[𝓝 x] (fun _ => C) := by
    filter_upwards [(hopen i).mem_nhds hbuffer] with y hy
    exact hplateau i y hy
  rw [mvfderiv, hlocal.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
  simp [mfderiv_const]

/-- The term obtained by differentiating the strength and multiplying by
the distributed coefficient is the zero linear map at every material point. -/
theorem copy_strength_differential_term_eq_zero
    (χ : SmoothPartitionOfUnity ι I M s) (hχ : χ.IsSubordinate U)
    (g : M → F) (strength : ι → M → ℝ) (C : ℝ)
    (hopen : ∀ i, IsOpen (U i)) (hplateau : ∀ i y, y ∈ U i → strength i y = C)
    (i : ι) (x : M) :
    (mvfderiv I (strength i) x).smulRight (χ i x • g x) = 0 := by
  by_cases hx : x ∈ tsupport (fun y => χ i y • g y)
  · rw [copy_strength_mvfderiv_zero_on_tsupport χ hχ g strength C hopen hplateau i hx]
    exact ContinuousLinearMap.zero_smulRight
  · have hzero := image_eq_zero_of_notMem_tsupport (f := fun y => χ i y • g y) hx
    change χ i x • g x = 0 at hzero
    rw [hzero, ContinuousLinearMap.smulRight_zero]

end CriticalEmbedding.Incidence
