module

public import CriticalEmbedding.ThirdBatch01.ParametricRootSeparation
public import CriticalEmbedding.ThirdBatch05.CompactRootExceptions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Root exceptions along a continuous parameter map

The marked equation has ambient differentiability at the parameters visited
by the map. Compactness of the marks makes the exceptional preimage closed
in the parameter space of that map.
-/

public section

namespace CriticalEmbedding.ThirdBatch05

/-- The parameters whose equations have a singular marked zero or two
distinct marked zeros form a closed preimage along a continuous map. -/
theorem isClosed_two_or_singular_marked_zero_preimage
    {Q P E F : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (g : Q → P) (hg : Continuous g)
    (hf : ∀ (q : Q) (z : K), ContDiffAt ℝ 1 f (g q, (z : E))) :
    IsClosed (g ⁻¹' {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0}) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : Q × K → P × E := fun w => (g w.1, (w.2 : E))
  have hj : Continuous j :=
    (hg.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hvalue : Continuous (fun w => f (j w)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hf w.1 w.2).continuousAt.comp (f := j) (x := w) hj.continuousAt
  have hderiv : Continuous (fun w => fderiv ℝ f (j w)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ((hf w.1 w.2).continuousAt_fderiv one_ne_zero).comp
      (f := j) (x := w) hj.continuousAt
  let A : Q × K → E →L[ℝ] F := fun w =>
    (fderiv ℝ f (j w)).comp (ContinuousLinearMap.inr ℝ P E)
  have hA : Continuous A := hderiv.clm_comp_const (ContinuousLinearMap.inr ℝ P E)
  let R : Set (Q × K) := {w | f (j w) = 0}
  let S : Set (Q × K) := R ∩ {w | Function.Injective (A w)}ᶜ
  have hroot : IsClosed R := isClosed_eq hvalue continuous_const
  have hopen : IsOpen {w : Q × K | Function.Injective (A w)} :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := F)).preimage hA
  have hsingular : IsClosed S := hroot.inter hopen.isClosed_compl
  change IsClosed {q : Q | (∃ z, (q, z) ∈ S) ∨
    ∃ a b, a ≠ b ∧ (q, a) ∈ R ∧ (q, b) ∈ R}
  apply isClosed_root_exception_parameters hroot hsingular
  intro q z hz hregular
  have hsplit : Function.Injective (A (q, z)) := by
    by_contra h
    exact hregular ⟨hz, h⟩
  have hpartial : fderiv ℝ (fun y : E => f (g q, y)) (z : E) =
      (fderiv ℝ f (g q, (z : E))).comp (ContinuousLinearMap.inr ℝ P E) :=
    (((hf q z).hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp (z : E)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (g q) (z : E))).fderiv
  have hi : Function.Injective (fderiv ℝ (fun y : E => f (g q, y)) (z : E)) := by
    rw [hpartial]
    exact hsplit
  obtain ⟨c, hc, U, hU, V, hV, hchord⟩ :=
    CriticalEmbedding.ThirdBatch01.exists_uniform_vertical_chord_lower f (g q) (z : E) (hf q z) hi
  obtain ⟨U₀, hUsub, hUopen, hgq⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hVsub, hVopen, hz₀⟩ := mem_nhds_iff.mp hV
  refine ⟨g ⁻¹' U₀, hUopen.preimage hg, hgq, (Subtype.val : K → E) ⁻¹' V₀,
    hVopen.preimage continuous_subtype_val, hz₀, ?_⟩
  intro q' hq' a ha b hb hqa hqb
  change f (g q', (a : E)) = 0 at hqa
  change f (g q', (b : E)) = 0 at hqb
  have hbound := hchord (g q') (hUsub hq') (a : E) (hVsub ha) (b : E) (hVsub hb)
  rw [hqa, hqb, sub_self, norm_zero] at hbound
  apply Subtype.ext
  by_contra hne
  exact (not_lt_of_ge hbound) (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

end CriticalEmbedding.ThirdBatch05
