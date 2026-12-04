import CriticalEmbedding.Foundations.Phase1.KernelBundle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual kernels of a constant-rank family

The second fundamental form may be written with an ambient codomain even
though its image lies in the normal space. Ambient surjectivity is therefore
not an appropriate premise. Locally constant rank suffices for the true
kernel charts: project to the center range, apply the surjective-family
construction, and prove equality of kernels using rank-nullity.

This supplies the constant-rank part of TeX 29--35 and 2523--2527 without
asserting that the paper's actual geometric row family has the stated rank.
-/

noncomputable section
open Set
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {S W : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Compression to the fixed range at the center, retaining the original
source and the actual center-range subtype. -/
def centerRangeRow (b c : S →L[ℝ] W) : S →L[ℝ] b.range :=
  b.range.orthogonalProjectionOnto.comp c

theorem centerRangeRow_surjective (b : S →L[ℝ] W) :
    Function.Surjective (centerRangeRow b b) := by
  intro y
  obtain ⟨v, hv⟩ := y.property
  change b v = (y : W) at hv
  refine ⟨v, ?_⟩
  change b.range.orthogonalProjectionOnto (b v) = y
  rw [hv]
  exact b.range.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem centerRangeRow_ker (b : S →L[ℝ] W) :
    (centerRangeRow b b).ker = b.ker := by
  ext v
  constructor
  · intro hv
    change b.range.orthogonalProjectionOnto (b v) = 0 at hv
    have hp := b.range.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨b v, ⟨v, rfl⟩⟩ : b.range)
    have hz : (⟨b v, ⟨v, rfl⟩⟩ : b.range) = 0 := hp.symm.trans hv
    exact congrArg Subtype.val hz
  · intro hv
    change b.range.orthogonalProjectionOnto (b v) = 0
    change b v = 0 at hv
    rw [hv, map_zero]

/-- A genuinely constant-rank family has smooth local charts for its actual
kernels, including the rank-zero and zero-dimensional-kernel cases. The
codomain need not equal the image. All rank hypotheses are explicit. -/
theorem exists_local_constantRank_kernel_chart
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) {x₀ : X} (hx₀ : x₀ ∈ O)
    (hrank : ∀ x ∈ O, Module.finrank ℝ (B x).range =
      Module.finrank ℝ (B x₀).range) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → (B x₀).ker →L[ℝ] S, ContDiffOn ℝ ∞ A U ∧
        ∀ x ∈ U, ∃ φ : (B x₀).ker ≃L[ℝ] (B x).ker,
          (∀ u, (φ u : S) = A x u) ∧
          ∀ v : (B x).ker, φ.symm v = (B x₀).ker.orthogonalProjectionOnto (v : S) := by
  let C : X → S →L[ℝ] (B x₀).range := fun x => centerRangeRow (B x₀) (B x)
  have hC : ContDiffOn ℝ ∞ C O := contDiffOn_const.clm_comp hB
  have hc0 : (C x₀).ker = (B x₀).ker := centerRangeRow_ker (B x₀)
  have hc := exists_local_kernel_chart C hO hC hx₀ (centerRangeRow_surjective (B x₀))
  let P (K₀ : Submodule ℝ S) : Prop :=
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → K₀ →L[ℝ] S, ContDiffOn ℝ ∞ A U ∧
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
