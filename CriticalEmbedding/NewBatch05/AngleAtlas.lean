import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Smooth charts on the original angle modulo two pi

The global homeomorphism from the physical angle to the complex unit circle
pulls back its stereographic charts. Their changes of coordinates are exactly
the old circle transitions on the same domains.
-/

noncomputable section

open Manifold Set
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)
private abbrev angleHomeomorph : Real.Angle ≃ₜ Circle := AddCircle.homeomorphCircle'

/-- The actual circle atlas pulled back along the angle-to-circle homeomorphism. -/
@[instance_reducible] def realAngleChartedSpace : ChartedSpace AngleModel Real.Angle := by
  letI : ChartedSpace Circle Real.Angle :=
    angleHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  exact ChartedSpace.comp AngleModel Circle Real.Angle

private theorem mem_angleAtlas_iff (c : OpenPartialHomeomorph Real.Angle AngleModel) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    c ∈ atlas AngleModel Real.Angle ↔ ∃ d ∈ atlas AngleModel Circle,
      c = angleHomeomorph.transOpenPartialHomeomorph d := by
  change c ∈ Set.image2 OpenPartialHomeomorph.trans {angleHomeomorph.toOpenPartialHomeomorph}
    (atlas AngleModel Circle) ↔ _
  constructor
  · rintro ⟨a, ha, d, hd, had⟩
    have ha' : a = angleHomeomorph.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp ha
    subst a
    exact ⟨d, hd, had.symm.trans (angleHomeomorph.transOpenPartialHomeomorph_eq_trans d).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, Set.mem_singleton _, d, hd, (angleHomeomorph.transOpenPartialHomeomorph_eq_trans d).symm⟩

/-- The transported angle atlas is compatible at every differentiability order. -/
theorem realAngle_isManifold (n : ℕ∞ω) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    IsManifold (𝓡 1) n Real.Angle := by
  let : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  let : HasGroupoid Real.Angle (contDiffGroupoid n (𝓡 1)) := {
    compatible := by
      intro c d hc hd
      obtain ⟨u, hu, rfl⟩ := (mem_angleAtlas_iff c).mp hc
      obtain ⟨v, hv, rfl⟩ := (mem_angleAtlas_iff d).mp hd
      rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
      exact (contDiffGroupoid n (𝓡 1)).compatible hu hv }
  exact IsManifold.mk' (𝓡 1) n Real.Angle

/-- The same physical angle-to-circle homeomorphism is a diffeomorphism
between the transported angle atlas and the original circle atlas. -/
def realAngleCircleDiffeomorph (n : ℕ∞ω) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    Diffeomorph (𝓡 1) (𝓡 1) Real.Angle Circle n := by
  letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  letI : IsManifold (𝓡 1) n Real.Angle := realAngle_isManifold n
  refine { toEquiv := angleHomeomorph.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro θ
    let c := chartAt AngleModel (angleHomeomorph θ)
    let χ := angleHomeomorph.transOpenPartialHomeomorph c
    have hc := chart_mem_atlas AngleModel (angleHomeomorph θ)
    have hχ : χ ∈ atlas AngleModel Real.Angle := (mem_angleAtlas_iff χ).mpr ⟨c, hc, rfl⟩
    have hθ : angleHomeomorph θ ∈ c.source := mem_chart_source AngleModel _
    have hθ' : θ ∈ χ.source := hθ
    have hf := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 1) (n := n)
      (IsManifold.subset_maximalAtlas hχ) hθ'
    have hi := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := n)
      (IsManifold.subset_maximalAtlas hc) (c.map_source hθ)
    apply (hi.comp θ hf).congr_of_eventuallyEq
    filter_upwards [χ.open_source.mem_nhds hθ'] with y hy
    exact (c.left_inv (show angleHomeomorph y ∈ c.source from hy)).symm
  · intro u
    let c := chartAt AngleModel u
    let χ := angleHomeomorph.transOpenPartialHomeomorph c
    have hc := chart_mem_atlas AngleModel u
    have hχ : χ ∈ atlas AngleModel Real.Angle := (mem_angleAtlas_iff χ).mpr ⟨c, hc, rfl⟩
    have hu : u ∈ c.source := mem_chart_source AngleModel u
    have ht : c u ∈ χ.target := c.map_source hu
    have hf := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 1) (n := n)
      (IsManifold.subset_maximalAtlas hc) hu
    have hi := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := n)
      (IsManifold.subset_maximalAtlas hχ) ht
    apply (hi.comp u hf).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hu] with v hv
    exact congrArg angleHomeomorph.symm (c.left_inv hv).symm

theorem realAngleCircleDiffeomorph_apply (n : ℕ∞ω) (θ : Real.Angle) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    realAngleCircleDiffeomorph n θ = θ.toCircle := rfl

theorem realAngleCircleDiffeomorph_symm_apply (n : ℕ∞ω) (u : Circle) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    (realAngleCircleDiffeomorph n).symm u = ((Complex.arg (u : ℂ) : ℝ) : Real.Angle) := rfl

#print axioms realAngleChartedSpace
#print axioms realAngle_isManifold
#print axioms realAngleCircleDiffeomorph
#print axioms realAngleCircleDiffeomorph_apply
#print axioms realAngleCircleDiffeomorph_symm_apply

end CriticalEmbedding.NewBatch05
