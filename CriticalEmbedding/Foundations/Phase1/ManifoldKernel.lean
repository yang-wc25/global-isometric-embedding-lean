import CriticalEmbedding.Foundations.Phase1.ConstantRankKernel
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Kernel graphs over an arbitrary smooth parameter manifold

The operator-space graph construction is pulled back along the actual row
family. This allows material and marked parameters, including manifolds with
corners, without a global parameter chart or a tangent-space replacement.
The constant-rank version retains the original ambient codomain and its true
kernel. TeX 35, 772--775 and 2523--2527 supply the motivating parameter bases.
-/

noncomputable section
open Set Manifold
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {S W X EX HX : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

/-- Surjectivity at the center gives actual local kernel charts over any
smooth parameter manifold, by pullback from the space of row operators. -/
theorem exists_local_kernel_chart_over_manifold
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O)
    (hB : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] W) ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O) (honto : Function.Surjective (B x₀)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → (B x₀).ker →L[ℝ] S,
        ContMDiffOn IX 𝓘(ℝ, (B x₀).ker →L[ℝ] S) ∞ A U ∧
        ∀ x ∈ U, ∃ φ : (B x₀).ker ≃L[ℝ] (B x).ker,
          (∀ u, (φ u : S) = A x u) ∧
          ∀ v : (B x).ker, φ.symm v = (B x₀).ker.orthogonalProjectionOnto (v : S) := by
  obtain ⟨G, hG, hxG, _, A, hA, hchart⟩ :=
    exists_local_kernel_chart (fun b : S →L[ℝ] W => b) isOpen_univ contDiffOn_id
      (mem_univ (B x₀)) honto
  let U := O ∩ B ⁻¹' G
  have hU : IsOpen U := hB.continuousOn.isOpen_inter_preimage hO hG
  refine ⟨U, hU, ⟨hx₀, hxG⟩, inter_subset_left, fun x => A (B x), ?_, ?_⟩
  · exact hA.contMDiffOn.comp (hB.mono (show U ⊆ O from inter_subset_left))
      (fun x hx => hx.2)
  · intro x hx
    exact hchart (B x) hx.2

/-- Constant rank, rather than ambient surjectivity, suffices for the same
local true-kernel charts over a general parameter manifold. -/
theorem exists_local_constantRank_kernel_chart_over_manifold
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O)
    (hB : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] W) ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O)
    (hrank : ∀ x ∈ O, Module.finrank ℝ (B x).range =
      Module.finrank ℝ (B x₀).range) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → (B x₀).ker →L[ℝ] S,
        ContMDiffOn IX 𝓘(ℝ, (B x₀).ker →L[ℝ] S) ∞ A U ∧
        ∀ x ∈ U, ∃ φ : (B x₀).ker ≃L[ℝ] (B x).ker,
          (∀ u, (φ u : S) = A x u) ∧
          ∀ v : (B x).ker, φ.symm v = (B x₀).ker.orthogonalProjectionOnto (v : S) := by
  let C : X → S →L[ℝ] (B x₀).range := fun x => centerRangeRow (B x₀) (B x)
  have hC : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] (B x₀).range) ∞ C O :=
    contMDiffOn_const.clm_comp hB
  have hc0 : (C x₀).ker = (B x₀).ker := centerRangeRow_ker (B x₀)
  have hc := exists_local_kernel_chart_over_manifold C hO hC hx₀
    (centerRangeRow_surjective (B x₀))
  let P (K₀ : Submodule ℝ S) : Prop :=
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → K₀ →L[ℝ] S, ContMDiffOn IX 𝓘(ℝ, K₀ →L[ℝ] S) ∞ A U ∧
        ∀ x ∈ U, ∃ φ : K₀ ≃L[ℝ] (C x).ker,
          (∀ u, (φ u : S) = A x u) ∧
          ∀ v : (C x).ker, φ.symm v = K₀.orthogonalProjectionOnto (v : S)
  have hc' : P (B x₀).ker := (congrArg P hc0) ▸ (show P (C x₀).ker from hc)
  obtain ⟨U, hU, hxU, hUO, A, hA, hchart⟩ := hc'
  refine ⟨U, hU, hxU, hUO, A, hA, ?_⟩
  intro x hx
  obtain ⟨φ, hφ, hψ⟩ := hchart x hx
  have hle : (B x).ker ≤ (C x).ker := by
    intro v hv
    change (B x₀).range.orthogonalProjectionOnto (B x v) = 0
    change B x v = 0 at hv
    rw [hv, map_zero]
  have hdim : Module.finrank ℝ (B x).ker = Module.finrank ℝ (C x).ker := by
    have h₀ := (B x₀).toLinearMap.finrank_range_add_finrank_ker
    have hₓ := (B x).toLinearMap.finrank_range_add_finrank_ker
    have hφdim := φ.toLinearEquiv.finrank_eq
    have hr := hrank x (hUO hx)
    omega
  have hker : (B x).ker = (C x).ker := Submodule.eq_of_le_of_finrank_eq hle hdim
  let R (K : Submodule ℝ S) : Prop :=
    ∃ ψ : (B x₀).ker ≃L[ℝ] K, (∀ u, (ψ u : S) = A x u) ∧
      ∀ v : K, ψ.symm v = (B x₀).ker.orthogonalProjectionOnto (v : S)
  change R (B x).ker
  exact (congrArg R hker.symm) ▸ (show R (C x).ker from ⟨φ, hφ, hψ⟩)

end CriticalEmbedding.Phase1
