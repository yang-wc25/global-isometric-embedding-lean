import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions

/-! Uniform bounds for the positive derivatives of transitions on the
original compact chart buffers. This argument does not use any choices
of frequencies, terminal sheets or installed packets. -/

noncomputable section
open Set Manifold IsManifold
open scoped ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

/-- Compact intersections of the original chart buffers pay the native
transition theorem. The common derivative price precedes both native
origins and the common terminal scale. -/
theorem compact_material_native_transition_price {L₀:Type*} [Fintype L₀]
    (charts:L₀→OpenPartialHomeomorph M Model)
    (maximal:∀ i,charts i∈IsManifold.maximalAtlas IM ∞ M)
    (cores:L₀→Set M) (compact:∀ i,IsCompact (cores i))
    (inside:∀ i,cores i⊆(charts i).source) (J:ℕ) :
    ∃ A:ℝ,1≤A ∧ ∀ i l (ci cl:Model) (scale:{s:ℝ // 0<s}),
      (scale:ℝ)≤1 → ∀ k,1≤k → k≤J → ∀ z:Model,
      z∈(nativeChart (charts l) cl scale).target →
      (nativeChart (charts l) cl scale).symm z∈cores i∩cores l →
      ‖iteratedFDeriv ℝ k ((nativeChart (charts i) ci scale) ∘
        (nativeChart (charts l) cl scale).symm) z‖≤A^k := by
  let windows:=fun i l=>(charts l) '' (cores i∩cores l)
  have compactWindows (i l:L₀) : IsCompact (windows i l) :=
    ((compact i).inter_right (compact l).isClosed).image_of_continuousOn
      ((charts l).continuousOn.mono (fun _ h=>inside l h.2))
  have domain (i l:L₀) : windows i l⊆
      (charts l).target∩(charts l).symm ⁻¹' (charts i).source := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(charts l).map_source (inside l hx.2),?_⟩
    change (charts l).symm (charts l x) ∈ (charts i).source
    rw [(charts l).left_inv (inside l hx.2)]
    exact inside i hx.1
  obtain ⟨A,one,paid⟩ := exists_finite_nativeTransition_power_bound
    charts maximal windows compactWindows domain J
  refine ⟨A,one,?_⟩
  intro i l ci cl scale small k positive enough z target inCores
  apply paid i l ci cl scale small k positive enough z
  have rawTarget : cl+(scale:ℝ) • z∈(charts l).target := target
  exact ⟨(nativeChart (charts l) cl scale).symm z,inCores,
    (charts l).right_inv rawTarget⟩

#print axioms compact_material_native_transition_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
