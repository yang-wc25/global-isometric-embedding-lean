import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Transport of a covariant two-tensor from any one of a fixed finite family
of material charts to the observer chart at the same point. Both slots are
pulled back by the same transition derivative (TeX 3520–3587, 3662–3675). -/

noncomputable section
open Manifold Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Convergence Convergence.Smoothing Correction.Phase1

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [Fintype ι]

/-- The observer is fixed by the physical point. Each possible material chart
contributes the squared norm of its actual transition derivative there. -/
def materialChartTensorPrice (e : ι → OpenPartialHomeomorph M (E n)) (x : M) : ℝ :=
  let d := chartAt (E n) x
  ∑ i, ‖fderiv ℝ ((e i : M → E n) ∘ (d.symm : E n → M)) (d x)‖ ^ 2

theorem materialChartTensorPrice_nonneg (e : ι → OpenPartialHomeomorph M (E n)) (x : M) :
    0 ≤ materialChartTensorPrice e x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The full tensor observed at the chart centre is controlled by its material
chart norm at that same physical point. The price works for every material
chart whose source contains the point. -/
theorem chartTensorField_le_material (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (R : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) (x : M) (i : ι) (hxi : x ∈ (e i).source) :
    ‖chartTensorField (chartAt (E n) x) R ((chartAt (E n) x) x)‖ ≤
      ‖chartTensorField (e i) R (e i x)‖ * materialChartTensorPrice e x := by
  let d := chartAt (E n) x
  let J (a : ι) := fderiv ℝ ((e a : M → E n) ∘ (d.symm : E n → M)) (d x)
  have hxd : x ∈ d.source := mem_chart_source (E n) x
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hback := d.left_inv hxd
  have hover : d.symm (d x) ∈ (e i).source := by
    rw [hback]
    exact hxi
  have ht := maximalTensorCoordinates_transition (he i) hd (continuousTensorSection R)
    (d.map_source hxd) hover
  rw [hback] at ht
  have hR : chartTensorField d R (d x) =
      (chartTensorField (e i) R (e i x)).bilinearComp (J i) (J i) := by
    rw [chartTensorField_eq_maximalCoordinates d R, chartTensorField_eq_maximalCoordinates (e i) R]
    exact ht
  have hJ : ‖J i‖ ^ 2 ≤ materialChartTensorPrice e x :=
    Finset.single_le_sum (f := fun a => ‖J a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖chartTensorField d R (d x)‖ = _ := congrArg norm hR
    _ ≤ ‖chartTensorField (e i) R (e i x)‖ * ‖J i‖ ^ 2 := norm_bilinearComp_same_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (chartTensorField (e i) R (e i x)).opNorm_nonneg

/-- Each actual pair of coordinate basis vectors has both norms one, so
extracting this scalar coefficient incurs no further factor. -/
theorem chartBilinCoefficient_le_material (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (R : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) (x : M) (i : ι) (hxi : x ∈ (e i).source)
    (k l : Fin n) :
    ‖chartBilinCoefficient (chartAt (E n) x) R (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) ((chartAt (E n) x) x)‖ ≤
      ‖chartTensorField (e i) R (e i x)‖ * materialChartTensorPrice e x := by
  let d := chartAt (E n) x
  let T := chartTensorField d R (d x)
  let v := EuclideanSpace.single k (1 : ℝ)
  let w := EuclideanSpace.single l (1 : ℝ)
  have hv : ‖v‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one k
  have hw : ‖w‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one l
  change ‖T v w‖ ≤ _
  calc
    ‖T v w‖ ≤ ‖T v‖ * ‖w‖ := (T v).le_opNorm w
    _ ≤ (‖T‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg w)
    _ = ‖T‖ := by simp only [hv, hw, mul_one]
    _ ≤ _ := chartTensorField_le_material e he R x i hxi

end CriticalEmbedding.NewBatch09
