module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Orthogonalizing two smooth columns in a stable trivialization

The line cancellation in manuscript lines 167–174 uses orthonormal columns.
The two ordered columns of a general smooth trivialization are linearly
independent. Gram–Schmidt gives smooth orthonormal fields in the same plane,
without a choice of charts or local frames.
-/

public section
noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {X H M V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem smooth_unit_normalization (s : M → V)
    (hs : ContMDiff I 𝓘(ℝ, V) ∞ s) (h0 : ∀ x, s x ≠ 0) :
    ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ ‖s x‖⁻¹ • s x) := by
  have hscalar : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖s x‖⁻¹) := by
    intro x
    have h : ContDiffAt ℝ ∞ (fun v : V ↦ ‖v‖⁻¹) (s x) :=
      (contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.mpr (h0 x))
    exact h.contMDiffAt.comp x (hs x)
  exact hscalar.smul hs

/-- A single global ordered orthonormal pair spans the planes of the given
smooth independent columns. The first column is normalized before subtracting
its component from the second. -/
theorem exists_smooth_orthonormal_twoFrame (s₁ s₂ : M → V)
    (hs₁ : ContMDiff I 𝓘(ℝ, V) ∞ s₁) (hs₂ : ContMDiff I 𝓘(ℝ, V) ∞ s₂)
    (hind : ∀ x, LinearIndependent ℝ ![s₁ x, s₂ x]) :
    ∃ a b : M → V, ContMDiff I 𝓘(ℝ, V) ∞ a ∧ ContMDiff I 𝓘(ℝ, V) ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      ∀ x, Submodule.span ℝ {s₁ x, s₂ x} = Submodule.span ℝ {a x, b x} := by
  let a (x : M) := ‖s₁ x‖⁻¹ • s₁ x
  let t (x : M) := inner ℝ (a x) (s₂ x)
  let c (x : M) := s₂ x - t x • a x
  let b (x : M) := ‖c x‖⁻¹ • c x
  have h₁ (x : M) : s₁ x ≠ 0 := (hind x).ne_zero 0
  have ha := smooth_unit_normalization s₁ hs₁ h₁
  have haunit (x : M) : ‖a x‖ = 1 := by simp [a, norm_smul, h₁ x]
  have ht : ContMDiff I 𝓘(ℝ) ∞ t :=
    (((innerSL ℝ (E := V)).contMDiff.comp ha).clm_apply hs₂)
  have hsub : ContDiff ℝ ∞ (fun z : V × V ↦ z.1 - z.2) := contDiff_fst.sub contDiff_snd
  have hc : ContMDiff I 𝓘(ℝ, V) ∞ c := hsub.contMDiff.comp (hs₂.prodMk_space (ht.smul ha))
  have hcne (x : M) : c x ≠ 0 := by
    intro h
    have hcol : t x • a x = s₂ x := (sub_eq_zero.mp h).symm
    have hrel : (t x * ‖s₁ x‖⁻¹) • s₁ x + (-1 : ℝ) • s₂ x = 0 := by
      rw [← smul_smul]
      change t x • a x + (-1 : ℝ) • s₂ x = 0
      simp [hcol]
    have hcoeff := (LinearIndependent.pair_iff.mp (hind x) _ _ hrel).2
    norm_num at hcoeff
  have hb := smooth_unit_normalization c hc hcne
  have hperp (x : M) : inner ℝ (a x) (c x) = 0 := by
    simp [c, inner_sub_right, real_inner_smul_right, haunit, t]
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro x
    refine ⟨haunit x, ?_, ?_⟩
    · simp [b, norm_smul, hcne x]
    · simp [b, real_inner_smul_right, hperp x]
  · intro x
    let P := Submodule.span ℝ {s₁ x, s₂ x}
    let Q := Submodule.span ℝ {a x, b x}
    have h₁P : s₁ x ∈ P := Submodule.subset_span (by simp)
    have h₂P : s₂ x ∈ P := Submodule.subset_span (by simp)
    have haP : a x ∈ P := P.smul_mem _ h₁P
    have hcP : c x ∈ P := P.sub_mem h₂P (P.smul_mem _ haP)
    have haQ : a x ∈ Q := Submodule.subset_span (by simp)
    have hbQ : b x ∈ Q := Submodule.subset_span (by simp)
    have h₁Q : s₁ x ∈ Q := by
      simpa [a, smul_smul, h₁ x] using Q.smul_mem ‖s₁ x‖ haQ
    have hcQ : c x ∈ Q := by
      simpa [b, smul_smul, hcne x] using Q.smul_mem ‖c x‖ hbQ
    have h₂Q : s₂ x ∈ Q := by
      simpa only [c, sub_add_cancel] using Q.add_mem hcQ (Q.smul_mem (t x) haQ)
    exact le_antisymm
      (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁Q, h₂Q⟩))
      (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨haP, P.smul_mem ‖c x‖⁻¹ hcP⟩))

#print axioms exists_smooth_orthonormal_twoFrame

end CriticalEmbedding.NewBatch10
